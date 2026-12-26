import ColumnDirectLosDelta
import ColumnFineConstant
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate VpCountedFibre / vpCountedFibre_m (F j A n B) in M :=
  ⟪∀d,d∈B↔d∈A∧∃t,rd_entry0_sat_l(d,t,F)∧rd_entry0_sat_l(t,n,j)⟫

include Z in
theorem vp_cc_counted_constant {w D U F V T A:M.Domain}
    (hw:M.IsOmega w) (ultra:Maximal_d (ℳ:=M) D U) (cc:FilterZF.Cc_d w D U)
    (fn:M.IsSetFunctionFromTo J F D V) (size:M.CardinalLessOrEqual J T w)
    (au:M.mem A U) (range:∀d t,M.mem d A→Rd_entry_d d t F→M.mem t T):
    ∃t B,M.mem t T∧M.mem B U∧∀d,M.mem d B→Rd_entry_d d t F := by
  obtain ⟨j,ji⟩:=size
  obtainₛ P,pw:=⟪𝒫(D)⟫
  apply Classical.byContradiction
  intro no
  obtainₛ (point) G,gf,gr:=⟪n∈w ↦ B∈U | ∀d,d∈B↔d∈A∧¬∃t,rd_entry0_sat_l(d,t,F)∧rd_entry0_sat_l(t,n,j)⟫ using J
  case value =>
    intro n nw
    obtainₛ C,cr:=⟪d∈D | d∈A∧∃t,rd_entry0_sat_l(d,t,F)∧rd_entry0_sat_l(t,n,j)⟫
    obtainₛ E,er:=⟪d∈D | d∉C⟫
    have cu:¬M.mem C U:=by
      intro cU
      obtain ⟨d,dc⟩:=ultra.2.1 C cU
      obtain ⟨_,da,t,dt,tn⟩:=(cr d).mp dc
      refine no ⟨t,C,range d t da dt,cU,?_⟩
      intro d' dc'
      obtain ⟨_,_,t',dt',tn'⟩:=(cr d').mp dc'
      exact (ji.2 t' t n tn' tn) ▸ dt'
    have eu: M.mem E U:=(maximal_decides_d K pw ultra (fun d dc=>((cr d).mp dc).1) er).resolve_left cu
    obtain ⟨B,bU,ba,be⟩:=ultra.1.2.2.2 A E au eu
    obtainₛ N,nr:=⟪d∈A | ¬∃t,rd_entry0_sat_l(d,t,F)∧rd_entry0_sat_l(t,n,j)⟫
    have nu:=ultra.1.2.2.1 B N bU (fun d db=>(nr d).mpr ⟨ba d db,fun ⟨t,dt,tn⟩=>
      ((er d).mp (be d db)).2 ((cr d).mpr ⟨((er d).mp (be d db)).1,ba d db,t,dt,tn⟩)⟩)
      (fun d dn=>ultra.1.1 A au d ((nr d).mp dn).1)
    exact ⟨N,nu,nr,fun N' nr'=>Z.1.eq_of_same_members _ _ (fun d=>(nr d).trans (nr' d).symm)⟩
  obtain ⟨d,dd,hit⟩:=cc G (fn0_of_function_l K gf)
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨H,_,zh⟩:=gf.2.2 z zw
  have da:=(((gr z H).mp zh).2 d |>.mp (hit z H zw zh)).1
  obtain ⟨t,_,dt⟩:=fn.2.2 d dd
  obtain ⟨n,nw,tn⟩:=ji.1.2.2 t (range d t da dt)
  obtain ⟨B,_,nb⟩:=gf.2.2 n nw
  exact (((gr n B).mp nb).2 d |>.mp (hit n B nw nb)).2 ⟨t,dt,tn⟩

#print axioms vp_cc_counted_constant
end UltimateL.RouteCol

