import UBDerivedSignTable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate VpIterIndexMeasure / vp_iter_index_measure_m (G i U) in M using Z.1 :=
  ⟪∃s n tag t V,kpair0_sat_l(i,s,n)∧kpair0_sat_l(s,tag,t)∧rd_entry0_sat_l(n,V,G)∧
    ∀B,B∈U↔rd_entry0_sat_l(t,B,V)⟫
set_predicate VpIterIndexRows / vp_iter_index_rows_m (z o HT HS i H) in M :=
  ⟪∃s n tag t,kpair0_sat_l(i,s,n)∧kpair0_sat_l(s,tag,t)∧
    ((tag=z∧H=HT)∨(tag=o∧H=HS))⟫

include Z in
theorem vp_iter_index_tables {w F P₁ D G z o A I C HT HS:M.Domain}
    (pow:M.IsPowerSetOf P₁ F)(gf:M.IsSetFunctionFromTo J G w D)
    (good:∀n V,Rd_entry_d n V G→VpIterGood (M:=M) w F P₁ V)
    (ne:z≠o)(pair:Pair_d M A z o)
    (ip:M.IsCartesianProduct J I A F)(cp:M.IsCartesianProduct J C I w):
    ∃UY KY UG KG,M.IsSetFunctionFromTo J UG C UY∧M.IsSetFunctionFromTo J KG C KY∧
      (∀i U,Rd_entry_d i U UG↔M.mem i C∧VpIterIndexMeasure (M:=M) G i U)∧
      (∀i H,Rd_entry_d i H KG↔M.mem i C∧VpIterIndexRows (M:=M) z o HT HS i H):=by
  obtainₛ UY,up:=⟪𝒫(P₁)⟫
  obtain ⟨KY,kp⟩:=KP.exists_pair K HT HS
  obtainₛ (point) UG,uf,ur:=⟪i∈C ↦ U∈UY | VpIterIndexMeasure(G,i,U)⟫ using J
  case value =>
    intro i ic
    obtain ⟨s,si,n,nw,pair'⟩:=(cp i).mp ic
    obtain ⟨tag,ta,t,tf,pair''⟩:=(ip s).mp si
    obtain ⟨V,vD,nV⟩:=gf.2.2 n nw
    obtain ⟨U,ult,cc,read⟩:=(vp_iter_good_iff Z pow).mp (good n V nV) t tf
    refine ⟨U,(up U).mpr (fun B bu=>(pow B).mpr (ult.1.1 B bu)),⟨s,n,tag,t,V,pair',pair'',nV,read⟩,?_⟩
    rintro U' ⟨s',n',tag',t',V',p',p'',nV',read'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair' p'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair'' p''
    obtain rfl:=gf.1.2 _ _ _ nV nV'
    exact Z.1.eq_of_same_members U U' fun B=>(read B).trans (read' B).symm
  obtainₛ (point) KG,kf,kr:=⟪i∈C ↦ H∈KY | VpIterIndexRows(z,o,HT,HS,i,H)⟫ using J
  case value =>
    intro i ic
    obtain ⟨s,si,n,nw,pair'⟩:=(cp i).mp ic
    obtain ⟨tag,ta,t,tf,pair''⟩:=(ip s).mp si
    rcases (pair tag).mp ta with eq|eq
    · subst tag
      refine ⟨HT,(kp HT).mpr (.inl rfl),⟨s,n,z,t,pair',pair'',.inl ⟨fun _=>Iff.rfl,fun _=>Iff.rfl⟩⟩,?_⟩
      rintro H ⟨s',n',tag',t',p',p'',kind⟩
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair' p'
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair'' p''
      exact kind.elim (fun h=>(Z.1.eq_of_same_members H HT h.2).symm)
        (fun h=>(ne (Z.1.eq_of_same_members z o h.1)).elim)
    · subst tag
      refine ⟨HS,(kp HS).mpr (.inr rfl),⟨s,n,o,t,pair',pair'',.inr ⟨fun _=>Iff.rfl,fun _=>Iff.rfl⟩⟩,?_⟩
      rintro H ⟨s',n',tag',t',p',p'',kind⟩
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair' p'
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair'' p''
      exact kind.elim (fun h=>(ne (Z.1.eq_of_same_members o z h.1).symm).elim)
        (fun h=>(Z.1.eq_of_same_members H HS h.2).symm)
  exact ⟨UY,KY,UG,KG,uf,kf,ur,kr⟩

#print axioms vp_iter_index_tables
end UltimateL.HODSeat.RelativeDegree.Vopenka
