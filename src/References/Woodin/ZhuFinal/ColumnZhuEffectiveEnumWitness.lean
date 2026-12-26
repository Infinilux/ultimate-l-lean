import ColumnZhuEffectiveEnumRelative
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 4500000

set_predicate EffEnumWitness / effEnumWitness_m (w H h y F) in M using Z.1 :=
  ⟪∃S C p D, pair0_sat_l(p,H,y)∧tc_sat_l(p,S)∧rd_iter_sat_l(S,w,C)∧
      (∀u x,rd_entry0_sat_l(u,x,D)↔u∈H∧x∈C∧EffTermStep(w,H,C,h,y,p,D,u,x))∧
      (∀i x,rd_entry0_sat_l(i,x,F)↔i∈w∧EffEnumRow(w,H,C,h,D,y,i,x))⟫

include Z in
theorem eff_enum_witness {w H h y S C p D F:M.Domain}
    (v:EffLocalEnum Z w H h y S C p D F):EffEnumWitness w H h y F:=by
  obtain ⟨p',pp,tc⟩:=v.context.seed
  have eq:p'=p:=Z.1.eq_of_same_members _ _ fun a=>(pp a).trans (v.pair a).symm
  subst p'
  obtain ⟨ω,ow,lev⟩:=v.context.cl
  have eqω:ω=w:=(omega0_iff_l P v.context.hw).mp ow
  subst ω
  exact ⟨S,C,p,D,v.pair,tc,lev,v.law,v.read⟩

include Z in
theorem eff_enum_witness_unique {w H h y F F':M.Domain}
    (tr:M.TransitiveSet H)(v:EffEnumWitness w H h y F)(v':EffEnumWitness w H h y F'):
    ∀i x,Rd_entry_d i x F↔Rd_entry_d i x F':=by
  obtain ⟨S,C,p,D,pp,tc,lev,law,fr⟩:=v
  obtain ⟨S',C',p',D',pp',tc',lev',law',fr'⟩:=v'
  have eq:p'=p:=Z.1.eq_of_same_members _ _ fun a=>(pp' a).trans (pp a).symm
  subst p'
  have eq:S'=S:=(show Seed (M:=M) H y S' from ⟨p,pp,tc'⟩).unique Z ⟨p,pp,tc⟩
  subst S'
  have eq:C'=C:=rd_iter_unique_l P lev' lev
  subst C'
  have de:=eff_term_unfold_unique Z tr law law'
  exact fun i x=>(fr i x).trans ((and_congr Iff.rfl (eff_enum_row_congr de)).trans (fr' i x).symm)

#print axioms eff_enum_witness
#print axioms eff_enum_witness_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
