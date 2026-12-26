import ColumnZhuRankStableMinimum
import ColumnZhuGTGJointCase
import UBEffectiveJointLiteralGeneric
import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KW" => ZF.modelsKP W
set_option maxHeartbeats 6500000

noncomputable def ZhuStableDeck.image (j:FullMap M N)(d:ZhuStableDeck M):ZhuStableDeck N:=by
  refine ⟨j.map d.P,j.map d.L,j.map d.b,j.map d.p,j.map d.τ,j.map d.a,j.map d.R,j.map d.x,j.map d.f,j.map d.g,
    image_cond_order_l K W.1 j.map j.inj j.full d.order,j.mem.mpr d.bp,j.mem.mpr d.pp,?_,?_⟩
  · intro q qp
    obtain ⟨q0,qp0,rfl⟩:=(j.full d.P q).mp qp
    exact (image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) W.1 ..).mp (d.top q0 qp0)
  · obtain ⟨S,τS,ss⟩:=d.nt
    exact ⟨j.map S,j.mem.mpr τS,(image_supp_l K W.1 j.map j.inj j.full).mp ss⟩

#print axioms ZhuStableDeck.image
end UltimateL.RouteCol
