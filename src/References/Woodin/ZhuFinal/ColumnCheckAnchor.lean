import ColumnActualCheck
import YesMetaZFC.Model.Forcing.Ground.CheckPool
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
include Z W in
theorem checked_name_matches_ground_anchor {P T z b : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P T z) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T z (fun p=>M.mem (e.map p) H)) (hb : M.mem (e.map b) H)
    (j : FullMap (extension_l N W P T z (fun p=>M.mem (e.map p) H)) M)
    (law : ∀ x,ActualQValue W e P T z H x (j.map x))
    {a t : N.Domain} {x : (extension_l N W P T z (fun p=>M.mem (e.map p) H)).Domain}
    (cs : Check_d N b a t) (tx : Qval_d N P T z (fun p=>M.mem (e.map p) H) t x) :
    j.map x=e.map a := by
  obtain ⟨S,ts,supp⟩ := qval_name_l tx
  obtain ⟨R,V,F,edges,ev⟩ := nv_eval_exists_l Z H (e.map S)
  obtain ⟨u,_,tu⟩ := ev.function.2.1 (e.map t) (e.mem.mpr ts)
  have h := actual_check_valuation Z hb
    ((image_supp_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mp supp) edges ev
    (image_check_l e.map e.inj e.full (ZF.modelsKP W) Z.1 cs) (e.mem.mpr ts) tu
  exact ((actual_qvalue_eq_iff W Z e O hH gen (law x) ⟨t,S,R,V,F,tx,ts,supp,edges,ev,tu⟩).mpr rfl).trans h
#print axioms checked_name_matches_ground_anchor
end UltimateL.RouteCol

