import UBDerivedBornPairHomWitness
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Sealing.Measure
variable {W X:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain} {f:X.Domain} (j:FullMap W X)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- The actual born pair alphabet is precisely the checked
ground alphabet when its ordinal is the checked literal λ. -/
theorem zhu_born_lambda_frame (hw : W.IsOmega w) (s : Stage)
    {Y F : s.model.Domain}
    (pair : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Y (s.j.map w) (s.j.map lam))
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Y F) :
    ∃ Y0 F0, W.IsCartesianProduct I Y0 w lam ∧ Fseq_space_d I w Y0 F0 ∧ s.j.map Y0 = Y ∧ s.j.map F0 = F := by
  let Z0 := ZFC.models_zf_l s.zfc
  obtain ⟨Y0,p0⟩ := ZF.exists_cartesianProduct Z I w lam
  obtain ⟨F0,f0⟩ := ZF.fseq_space_exists_l I Z hw Y0
  have p1 := image_product_l (hEN := Z0.1) (hPN := KP.exists_pair (ZF.modelsKP Z0)) s.j.map s.j.inj s.j.full p0
  have ye : s.j.map Y0 = Y := Z0.1.eq_of_same_members _ _ fun y => (p1 y).trans (pair y).symm
  have hw0 := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP Z0) hw
  have f1 := image_fseq_l Z Z0 s.j.map s.j.inj s.j.full hw hw0 f0
  have fe : s.j.map F0 = F := by
    apply Z0.1.eq_of_same_members
    intro p
    rw [f1 p, fs p, ye]
  exact ⟨Y0,F0,p0,f0,ye,fe⟩

#print axioms zhu_born_lambda_frame
end UltimateL.HODSeat.RelativeDegree.Vopenka
