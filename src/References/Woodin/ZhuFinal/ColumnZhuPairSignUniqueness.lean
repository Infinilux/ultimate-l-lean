import ColumnZhuConcreteSignedTreesWithBit
import ColumnZhuBoundedProbeUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- Two actual pairs with the same old payoff, each genuinely
complemented in the same forcing extension, give the same signs for
all its reals. Ground cross-disjointness is preserved via the native
rank of the synchronized two-tree relation. This is the needed
uniqueness on newly born reals, not just equality on old reals. -/
theorem zhu_pair_sign_unique
    {w R D lam lam' Y F T S Y' F' T' S' Q U:M.Domain}
    (p:GroundPair Z w R D lam Y F T S)
    (p':GroundPair Z w R D lam' Y' F' T' S')
    (comp:QComplements (M:=M) Q U w Y F T S)
    (comp':QComplements (M:=M) Q U w Y' F' T' S')
    (O:Cond_order_d M Q U Q)
    {G:M.Domain→Prop}(g:Generic_d M Q U Q G)
    (j:FullMap M (extension_l M Z Q U Q G))
    (ground:∀a,Gval_d M Q U Q G a (j.map a)):
    let E:=extension_l M Z Q U Q G
    let I':=kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∀ x:E.Domain,Fn0_d (j.map w) (j.map w) x→
      (Tp_projection_d I' (j.map w) (j.map w) (j.map Y) (j.map F) (j.map T) x↔
       Tp_projection_d I' (j.map w) (j.map w) (j.map Y') (j.map F') (j.map T') x)∧
      (Tp_projection_d I' (j.map w) (j.map w) (j.map Y) (j.map F) (j.map S) x↔
       Tp_projection_d I' (j.map w) (j.map w) (j.map Y') (j.map F') (j.map S') x):=by
  let EZ:=preserves_zf_l O Z g
  have hw:=p.1.1
  have hw':=image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP EZ) hw
  have dc:=ZFC.dc_l I CM hw
  have first x (h:Tp_projection_d I w w Y F T x) (k:Tp_projection_d I w w Y' F' S' x):False:=by
    have hx:=h
    obtain ⟨_,_,_,xr,_⟩:=hx
    have fx:=fn0_of_function_l (ZF.modelsKP Z) xr
    exact ((p'.2.2.2.2.2 x fx).2.mp k) ((p.2.2.2.2.2 x fx).1.mp h)
  have second x (h:Tp_projection_d I w w Y' F' T' x) (k:Tp_projection_d I w w Y F S x):False:=by
    have hx:=h
    obtain ⟨_,_,_,xr,_⟩:=hx
    have fx:=fn0_of_function_l (ZF.modelsKP Z) xr
    exact ((p.2.2.2.2.2 x fx).2.mp k) ((p'.2.2.2.2.2 x fx).1.mp h)
  have d1:=tp_disjoint_image_l Z EZ j.map j.inj j.full hw hw' dc p.2.1 p'.2.1 p.2.2.1 p'.2.2.1
    p.2.2.2.1 p'.2.2.2.2.1 first
  have d2:=tp_disjoint_image_l Z EZ j.map j.inj j.full hw hw' dc p'.2.1 p.2.1 p'.2.2.1 p.2.2.1
    p'.2.2.2.1 p.2.2.2.2.1 second
  have total:=Cr_force_cover_d.truth_l CM (force_cover_of_complement Z O ((qComplements_iff Q U w Y F T S).mp comp)) O g j.map ground
  have total':=Cr_force_cover_d.truth_l CM (force_cover_of_complement Z O ((qComplements_iff Q U w Y' F' T' S').mp comp')) O g j.map ground
  dsimp only
  intro x xr
  constructor
  · exact ⟨fun h=>(total' x xr).elim id (fun k=>(d1 x h k).elim),
      fun h=>(total x xr).elim id (fun k=>(d2 x h k).elim)⟩
  · exact ⟨fun h=>(total' x xr).elim (fun k=>(d2 x k h).elim) id,
      fun h=>(total x xr).elim (fun k=>(d1 x k h).elim) id⟩

#print axioms zhu_pair_sign_unique
end UltimateL.RouteCol
