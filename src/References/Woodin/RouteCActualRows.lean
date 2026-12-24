import RouteCClopenRow
import RouteCClopenPaste
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.HODSeat.RouteB
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000 in
theorem first_digit_rows_in_level {w R f g z b Q S β U E : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (wb : M.mem w β) (wU : M.mem w U)
    (cross : ∀ C,M.mem C U → ∀ a,M.mem a β → ∃ Y,M.mem Y U ∧ Relative.Ja_value_d C a Y)
    (zero : ∀ i,¬M.mem i z) (zw : M.mem z w) (bw : M.mem b w)
    (qf : M.IsSetFunctionFromTo J Q w U)
    (er : ∀ c,M.mem c E ↔ M.mem c R ∧ ∃ k,M.mem k w ∧ RouteEdgeRow Z w R f g z b Q k c) :
    ∀ k,M.mem k w → ∃ B,M.mem B U ∧ M.MemberSubset B R ∧
      ∀ c,M.mem c R → Rd_entry_d z k c → (M.mem c E ↔ M.mem c B) := by
  let ut := ja_transitive_l S (ZF.models_kpi_l Z) tr lev.2
  intro k kw
  by_cases some : ∃ c,M.mem c E ∧ Rd_entry_d z k c
  · obtain ⟨c₀,h₀,zk₀⟩ := some
    obtain ⟨_,k',_,_,a₀,_,a₁,_,pair₀,u₀,v₀,
      ⟨i,p₀,F,rt₀,iF,_⟩,⟨j,p₁,G,rt₁,jG,_⟩,_⟩ := (er c₀).mp h₀
    obtain ⟨B,bU,law⟩ := Clopen.actual_local_block Z real idx lim tr lev rU wb wU cross zw bw rt₀.2.2.1 rt₁.2.2.1 (qf.output_mem_of_pairMember iF) (qf.output_mem_of_pairMember jG)
    refine ⟨B,bU,fun c cb=>((law c).mp cb).1,?_⟩
    intro c cr zk
    constructor
    · intro ec
      obtain ⟨_,l,_,_,a,ar,a',ar',pair,u,v,⟨i',p,F',rt,iF',pu⟩,⟨j',p',G',rt',jG',pv⟩,uv⟩ := (er c).mp ec
      have head h (zh : Rd_entry_d z h c₀) : Rd_entry_d z h c :=
        (fn0_function_l K pair₀.1).1.2 z k h zk₀ zh ▸ zk
      obtain ⟨rfl,rfl⟩ := paired_routes_same_tags Z zw idx pair₀ pair rt₀ rt rt₁ rt' head
      obtain rfl := qf.1.2 i F F' iF iF'
      obtain rfl := qf.1.2 j G G' jG jG'
      exact (law c).mpr ⟨cr,a,ar,a',ar',pair,p,(real.2 _).mpr (fn0_function_l K rt.2.1),
        p',(real.2 _).mpr (fn0_function_l K rt'.2.1),(tinyRoute_iff Z real.1 zero idx).mpr rt,
        (tinyRoute_iff Z real.1 zero idx).mpr rt',u,v,pu,pv,uv⟩
    · intro cb
      obtain ⟨_,a,ar,a',ar',pair,p,_,p',_,rt,rt',u,v,pu,pv,uv⟩ := (law c).mp cb
      exact (er c).mpr ⟨cr,k,kw,zk,a,ar,a',ar',pair,u,v,
        ⟨i,p,F,(tinyRoute_iff Z real.1 zero idx).mp rt,iF,pu⟩,
        ⟨j,p',G,(tinyRoute_iff Z real.1 zero idx).mp rt',jG,pv⟩,uv⟩
  · exact ⟨z,ut w wU z zw,fun c cz=>(zero c cz).elim,fun c _ zk=>
      ⟨fun h=>(some ⟨c,h,zk⟩).elim,fun h=>(zero c h).elim⟩⟩

theorem choose_column_rows {w R U z E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (parts : ∀ k,M.mem k w → ∃ B,M.mem B U ∧ M.MemberSubset B R ∧
      ∀ c,M.mem c R → Rd_entry_d z k c → (M.mem c E ↔ M.mem c B)) :
    ∃ D,M.IsSetFunctionFromTo J D w U ∧
     (∀ k B,Rd_entry_d k B D → M.MemberSubset B R) ∧
     ∀ k B,Rd_entry_d k B D → ∀ c,M.mem c R → Rd_entry_d z k c → (M.mem c E ↔ M.mem c B) := by
  obtainₛ V,un := ⟪w ∪ U⟫
  obtainₛ W,_rel,read := ⟪k,B ∈ V | B ⊆ R ∧
    ∀ c ∈ R,rd_entry0_sat_l(z,k,c) → (c ∈ E ↔ c ∈ B)⟫ using J
  obtain ⟨D,df,got⟩ := dc_uniformize_l Z real.1 dc (X:=U) (R:=W) (by
    intro k kw
    obtain ⟨B,bu,sub,h⟩ := parts k kw
    exact ⟨B,bu,(read k B).mpr ⟨(un k).mpr (.inl kw),(un B).mpr (.inr bu),sub,h⟩⟩)
  exact ⟨D,fn0_function_l K df,fun k B kb=>((read k B).mp (got k B kb)).2.2.1,
    fun k B kb=>((read k B).mp (got k B kb)).2.2.2⟩
#print axioms first_digit_rows_in_level
#print axioms choose_column_rows
end UltimateL.RouteA

