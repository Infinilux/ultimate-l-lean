import ColumnVpStrategicLocalGoal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem relative_factor_real_chart {w R S z d U T : M.Domain}
    (real : Baire_d I w R) (zr : M.mem z R) (deg : RelDegree R S z d)
    (seed : Seed (M:=M) S d U) (space : Fseq_space_d I w w T) :
    let W := la_model_zf_l U Z seed.transitive
    ∃(v d' T' : (relativeModel Z U).Domain),v.val=w∧d'.val=d∧T'.val=T∧
      Baire_d (kp_pair_l (ZF.modelsKP W)) v d'∧Fseq_space_d (kp_pair_l (ZF.modelsKP W)) v v T' := by
  intro W
  let N := relativeModel Z U
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨U0,old⟩ := seed_exists Z S z
  have same := relative_degree_factor Z real zr old deg seed
  obtain ⟨v,hw⟩ := ZF.exists_omega W
  have vw : v.val=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hw)).symm
  let d' : N.Domain := ⟨d,seed.contains_right Z⟩
  have real' : Baire_d J v d' := by
    refine ⟨hw,?_⟩
    intro x
    constructor
    · intro xd
      have xdM : M.mem x.val d := e.mem.mpr xd
      have xf := (real.2 x.val).mp ((deg x.val).mp xdM).1
      exact function_down Z W e (show M.IsSetFunctionFromTo I (e.map x) (e.map v) (e.map v) from by
        rw [show e.map v=w from vw]; exact xf)
    · intro xf
      have xfM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full xf
      rw [show e.map v=w from vw] at xfM
      exact e.mem.mp ((deg x.val).mpr ⟨(real.2 x.val).mpr xfM,(rel_le_seed Z old).mpr ((same x.val).mpr x.property)⟩)
  obtain ⟨T',space'⟩ := ZF.fseq_space_exists_l J W hw v
  have Teq : e.map T'=T := Z.1.eq_of_same_members _ _ fun t=>
    ((finite_natural_space_image Z W e hw space' t).trans (vw.symm ▸ space t).symm)
  exact ⟨v,d',T',vw,rfl,Teq,real',space'⟩

#print axioms relative_factor_real_chart
end UltimateL.RouteCol

