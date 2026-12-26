import ColumnZhuClassLos
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z ZE in
theorem zhu_class_models_zf {i:FullMap M E} {w R S D b C μ P L o tsec:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z i w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec):
    (zhuClassModel Z ZE base).Models ZF := by
  let N:=zhuClassModel Z ZE base
  let e:=zhuClassMap Z ZE base
  refine ⟨?_,?_⟩
  · refine ⟨?_⟩
    intro b c same
    apply e.inj
    apply ZE.1.eq_of_same_members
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
    have h:=zhu_class_full_los Z ZE base frm sentence.formula sentence.freeClosed Fin.elim0 Fin.elim0
      (fun i=>i.elim0) ρ
    apply h.mp
    obtain ⟨p,pg⟩:=base.gen.inhabited
    refine ⟨p,pg,fun d dp=>?_⟩
    have dd:=((base.pc p).mp (base.gen.proper p pg).1).1 d dp
    obtain ⟨T,dt,tf,tr⟩:=zhu_local_frame_at Z frm dd
    let W:=la_model_zf_l T Z tr
    have read:=zhu_local_truth_read Z sentence.freeClosed frm.read tf dt (fs:=Fin.elim0)
      (fun i=>i.elim0) tr
    exact read.mpr ⟨Fin.elim0,fun i=>i.elim0,W.2 sentence ax _⟩

#print axioms zhu_class_models_zf
end UltimateL.RouteCol
