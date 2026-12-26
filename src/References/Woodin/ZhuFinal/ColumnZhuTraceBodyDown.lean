import ColumnZhuCheckedDeckTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 6000000

noncomputable def ZhuJointCertDeck.image (j:FullMap M E)(d:ZhuJointCertDeck M Z):ZhuJointCertDeck E ZE:=
  ⟨j.map d.w,j.map d.lam,j.map d.P,j.map d.Q,j.map d.C,j.map d.rmap,j.map d.dmap,j.map d.F,j.map d.T,
    j.map d.NP,j.map d.one,j.map d.y,image_omega_kp_l j.map j.inj j.full Z KE d.hw,
    (KP.kp_ord_image_l K KE j.map j.inj j.full).mp d.ol,zhu_npair_image Z ZE j d.np,
    zhu_global_cert_frame_image Z ZE j d.frame,
    image_fseq_l Z ZE j.map j.inj j.full d.hw (image_omega_kp_l j.map j.inj j.full Z KE d.hw) d.words,
    image_tree_l j.map j.inj j.full d.tree,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full d.yf⟩

noncomputable def ZhuTraceFrame.image (j:FullMap M E){d:ZhuJointCertDeck M Z}(p:ZhuTraceFrame Z d):
    ZhuTraceFrame ZE (d.image Z ZE j):=
  ⟨j.map p.H,j.map p.h,j.map p.R,
    eff_frame_image Z ZE j p.eff (image_omega_kp_l j.map j.inj j.full Z KE d.hw)⟩

include Z ZE in
/-- A successful whole trace in a genuine common ambient with extra
reals descends to the target forcing extension. A certified index
is truly countable in the outer ambient, and every ordinal is an
old ordinal of the target full-map model. BAD rank descent gives
the literal marked real, not a new name; the entire trace is then
obtained internally by Separation. -/
theorem zhu_trace_body_down (j:FullMap M E)(d:ZhuJointCertDeck M Z)(p:ZhuTraceFrame Z d)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧j.map a₀=a)
    {R z:E.Domain}(real:Baire_d JE (j.map d.w) R)(dc:Dc_d JE (j.map d.w))(zw:E.mem z (j.map d.w))(ne:z≠j.map d.one)
    (badEq:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) (j.map d.one) (j.map d.F) (j.map d.T))
    (badStrict:ZhuBadRankPack ZE (j.map d.w) (j.map d.lam) (j.map d.P) (j.map d.Q) (j.map d.C)
      (j.map d.NP) (j.map d.one) z (j.map d.F) (j.map d.T))
    {a X:E.Domain}(hit:ZhuTraceFrame.Body ZE (p.image Z ZE j) a X):
    ∃a₀ X₀,M.IsOrdinal a₀∧j.map a₀=a∧j.map X₀=X∧p.Body Z a₀ X₀:=by
  obtain ⟨b,F,bc,fe,xb⟩:=hit
  have oa:E.IsOrdinal a:=by obtain ⟨_,_,ra⟩:=bc;exact ra.1
  obtain ⟨a₀,oa₀,rfl⟩:=all a oa
  obtain ⟨s,sb,sc⟩:=zhu_global_counted_rank_forward ZE Z j d.frame d.hw d.np d.ol d.words d.tree d.yf real dc
    (zhu_rank_counted ZE bc) zw ne badEq badStrict bc
  obtain ⟨S,C,p₀,D,F₀,v⟩:=eff_frame_enum Z p.eff
  let pE:=p.image Z ZE j
  obtain ⟨S',C',p₀',D',F₁,v'⟩:=eff_frame_enum ZE pE.eff
  have same:j.map F₀=F₁:=eff_local_enum_image_eq Z ZE j v v'
  have comp:=eff_enum_witness_unique ZE pE.eff.tr fe (eff_enum_witness ZE v')
  have x₁:=zhu_cert_trace_bits_congr comp xb
  obtain ⟨X₀,x₀⟩:=zhu_cert_trace_bits_exists Z d.w p.R F₀ s
  have img:=zhu_cert_trace_bits_image Z ZE j x₀
  rw [same,sb] at img
  have ex:j.map X₀=X:=ZE.1.eq_of_same_members _ _ fun u=>(img u).trans (x₁ u).symm
  exact ⟨a₀,X₀,oa₀,rfl,ex,s,F₀,sc,eff_enum_witness Z v,x₀⟩

#print axioms zhu_trace_body_down
end UltimateL.RouteCol
