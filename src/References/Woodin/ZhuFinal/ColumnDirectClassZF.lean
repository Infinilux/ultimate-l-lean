import ColumnDirectClassLos
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_class_models_zf {w cf x D A a U o tsec:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U) (frm:VpLocalFrame cf x D tsec):
    (vpClassModel Z base).Models ZF := by
  let N:=vpClassModel Z base
  let e:=vpClassMap Z base
  refine ⟨?_,?_⟩
  · refine ⟨?_⟩
    intro b c same
    apply e.inj
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yb
      obtain ⟨v,vb,vy⟩:=(e.full b y).mp yb
      exact (e.full c y).mpr ⟨v,(same v).mp vb,vy⟩
    · intro yc
      obtain ⟨v,vc,vy⟩:=(e.full c y).mp yc
      exact (e.full b y).mpr ⟨v,(same v).mpr vc,vy⟩
  · intro sentence ax
    intro ρ
    have h:=vp_class_full_los Z base frm sentence.formula sentence.freeClosed Fin.elim0 Fin.elim0
      (fun i=>i.elim0) ρ
    apply h.mp
    refine ⟨D,base.ultra.1.2.1,fun d dd=>?_⟩
    obtain ⟨T,dt,tf,tr⟩:=vp_local_frame_at Z frm dd
    let W:=la_model_zf_l T Z tr
    have read:=vp_local_truth_read Z sentence.freeClosed base.cfFn frm.read tf dt (fs:=Fin.elim0)
      (fun i=>i.elim0) tr
    exact read.mpr ⟨Fin.elim0,fun i=>i.elim0,W.2 sentence ax _⟩

#print axioms vp_class_models_zf
end UltimateL.RouteCol

