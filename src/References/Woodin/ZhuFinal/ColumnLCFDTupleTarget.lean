import ColumnLCFDTupleQueries
import ColumnLCFDEtaTag
import ColumnLCFDStrongGoodRank
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCTupleTarget / lcTupleTarget_m (w R Ar J N F X) in M :=
  ⟪∀v,v∈X↔v∈R∧∀i∈w,∀α,rd_entry0_sat_l(i,α,F)→∀r∈R,VpSequenceRead(w,Ar,J,v,i,r)→rd_entry0_sat_l(r,α,N)⟫

set_predicate LCTupleRep / lcTupleRep_m (F N i r) in M using Z.1 :=
  ⟪∃α,rd_entry0_sat_l(i,α,F)∧rd_entry0_sat_l(r,α,N)⟫

theorem tuple_target_exists {w R Ar J N F c:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (ff:M.IsSetFunctionFromTo I F w c) (ns:M.IsSetSurjectiveOnto I N R c):
    ∃X,LCTupleTarget (M:=M) w R Ar J N F X∧∃v,M.mem v X:=by
  let φ:BinarySchema 2:=⟨closedₛ lcTupleRep_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ:Env M 2:=⟨fun i=>[F,N].get i,fun _=>F⟩
  have rd i r:φ.denote ρ i r↔∃α,Rd_entry_d i α F∧Rd_entry_d r α N:=by
    simp only [φ,schema_eval,lcTupleRep_sat_l C];rfl
  obtain ⟨G,gf,gr⟩:=ZFC.uniformize_formula_l I C φ ρ (X:=w) (Y:=R) (by
    intro i iw
    obtain ⟨α,ac,ia⟩:=ff.2.2 i iw
    obtain ⟨r,rr,ra⟩:=ns α ac
    exact ⟨r,rr,(rd i r).mpr ⟨α,ia,ra⟩⟩)
  obtain ⟨v,vr,read⟩:=vp_real_sequence_code Z real prod inj gf
  obtainₛ X,xr:=⟪v∈R | ∀i∈w,∀α,rd_entry0_sat_l(i,α,F)→∀r∈R,VpSequenceRead(w,Ar,J,v,i,r)→rd_entry0_sat_l(r,α,N)⟫
  exact ⟨X,xr,v,(xr v).mpr ⟨vr,fun i iw α ia r rr col=>by
    obtain ⟨β,ib,rb⟩:=(rd i r).mp (gr i r ((read i r iw rr).mpr col))
    exact ff.1.2 i β α ib ia ▸ rb⟩⟩

#print axioms tuple_target_exists
end UltimateL.RouteCol.LCFD
