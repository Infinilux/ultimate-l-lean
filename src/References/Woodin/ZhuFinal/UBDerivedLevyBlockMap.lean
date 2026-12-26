import UBDerivedLevyBlockCertificate
import UBDerivedCollapseRetarget
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include CW in
/-- Every bounded row-initial Levy block containing the largest collapse
coordinate κ is dense-equivalent to the one-coordinate κ-collapse.
This is an actual internal mapping with the Kripke lifting condition. -/
theorem vp_levy_block_dense_map {ω D κ a : W.Domain} (hw : W.IsOmega ω)
    (κD : W.mem κ D) (big : W.IsUncountableCardinal J ω κ)
    (suc : W.SuccessorOf a κ) (bound : W.MemberSubset D a) :
    ∃ B L b F R Γ, VpLevyBlock Z ω D κ B L∧
      W.mem b B∧(∀ q,W.mem q B→Entry_d W q b L)∧
      Cond_order_d W B L B∧Fseq_space_d J ω κ F∧
      (∀ p q,Entry_d W p q R↔W.mem p F∧W.mem q F∧W.MemberSubset q p)∧
      Cond_order_d W F R F∧Dmap_d F R F B L B Γ := by
  obtain ⟨B,L,block,sz⟩ := vp_levy_block_exists Z hw κD big suc bound
  obtain ⟨a,ha,top⟩ := vp_levy_block_top Z hw κD block
  have O := vp_levy_block_order Z block
  have cert := vp_levy_block_csurj Z hw ⟨ω,big.2⟩ block
  have nz : a≠B := fun eq=>KP.mem_irrefl_d K B (eq ▸ ha)
  have coll := cert.collapse_l Z O ha nz
  obtain ⟨b,T₀,w,f,hb,ab,hT,hw',name⟩ := coll.name_l CW O ha nz
  obtain ⟨C,F,S,Γ,cone,ordC,fs,so,ordF,map⟩ := kripke_map_l CW O hw big sz name hb ab hT hw'
  have CB : C=B := Z.1.eq_of_same_members C B fun p=>(cone p).trans
    ⟨And.left,fun bp=>⟨bp,fun eq=>KP.mem_irrefl_d K B (eq ▸ bp),top p bp⟩⟩
  subst C
  exact ⟨B,L,a,F,S,Γ,block,ha,top,O,fs,so,ordF,map⟩

#print axioms vp_levy_block_dense_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
