import UBDerivedLevyNativeRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate VpNativePos / vp_native_pos_m (ξ a n) in W :=
  ⟪∃ u y,KPair_d(a,u,y)∧KPair_d(u,ξ,n)⟫

set_predicate VpNativeAt / vp_native_at_m (p ξ n y) in W :=
  ⟪∃ u,KPair_d(u,ξ,n)∧entry_sat_l(u,y,p)⟫

set_predicate VpNativeFillValue / vp_native_fill_value_m (p ξ o n y) in W :=
  ⟪VpNativeAt(p,ξ,n,y)∨((¬∃ z,VpNativeAt(p,ξ,n,z))∧Formula.satisfies_extensionalEq_iff_eq(y,o))⟫

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
set_predicate VpNativeRow / vp_native_row_m (ω p ξ s) in W using I,(Extensional W) :=
  ⟪(∃ n∈ω,Formula.satisfies_isFunctionFromTo_iff(s,n,ξ))∧
    ∀ n y,VpNativeAt(p,ξ,n,y)→entry_sat_l(n,y,s)⟫
end

include CW in
theorem vp_native_row_total {ω lam X P R p ξ:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (native:Levy Z ω lam X P R) (pP:W.mem p P) (ξl:W.mem ξ lam) :
    ∃ s,VpNativeRow J ω p ξ s := by
  obtain ⟨fn,vals⟩ := (native.conditions p).mp pP
  have typed {n y} (at₀:VpNativeAt p ξ n y) : W.mem n ω∧W.mem y ξ := by
    obtain ⟨u,pu,uy⟩ := at₀
    obtain ⟨ζ,ζl,m,mw,pair,yζ⟩ := vals u y uy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pu pair
    exact ⟨mw,yζ⟩
  obtain ⟨o,oe,ow⟩ := hw.1.1
  by_cases empty:¬∃ n y,VpNativeAt p ξ n y
  · exact ⟨o,⟨o,ow,ds_empty_fun_l J oe⟩,fun n y ny=>(empty ⟨n,y,ny⟩).elim⟩
  obtain ⟨n₀,y₀,h₀⟩ := Classical.not_not.mp empty
  have yξ := (typed h₀).2
  have oξ : W.mem o ξ := by
    rcases KP.ordinal_trichotomy_l K (Structure.IsOrdinal.of_no_members oe) (ol.mem ξl) with e|lt|gt
    · exact (oe y₀ (e.symm ▸ yξ)).elim
    · exact lt
    · exact (oe ξ gt).elim
  let ρ : Env W 1 := ⟨fun _=>ξ,fun _=>ξ⟩
  let φ : UnarySchema 1 := {code:=closedₛ .existsE (vp_native_pos_m (.bound 2) (.bound 1) .newest)}
  have sat a : φ.denote ρ a↔∃ n,VpNativePos ξ a n := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,vp_native_pos_sat_l Z.1]; rfl
  obtain ⟨C,cr⟩ := ZF.separation_exists_d Z φ ρ p
  have cf := ZF.finite_subset_l J Z fn.2 (fun a aC=>((cr a).mp aC).1)
  let η : Env W 2 := ⟨fun i=>[ξ,p].get i,fun _=>p⟩
  let ψ : UnarySchema 2 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 3))
    (vp_native_pos_m (.bound 2) .newest (.bound 1)))}
  have psat n : ψ.denote η n↔∃ a,W.mem a p∧VpNativePos ξ a n := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_native_pos_sat_l Z.1]; rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z ψ η ω
  let τ : BinarySchema 1 := {code:=closedₛ vp_native_pos_m (.bound 2) (.bound 1) .newest}
  have tsat a n : τ.denote ρ a n↔VpNativePos ξ a n := by
    simp only [τ,schema_eval]; exact vp_native_pos_sat_l Z.1 _ _ _ _
  have image n : W.mem n D↔∃ a,W.mem a C∧τ.denote ρ a n := by
    refine (dr n).trans ⟨fun ⟨_,h⟩=>by
      obtain ⟨a,ap,h⟩ := (psat n).mp h
      exact ⟨a,(cr a).mpr ⟨ap,(sat a).mpr ⟨n,h⟩⟩,(tsat a n).mpr h⟩,fun ⟨a,aC,h⟩=>?_⟩
    obtain ⟨u,y,pa,pu⟩ := (tsat a n).mp h
    have ap := ((cr a).mp aC).1
    exact ⟨(typed ⟨u,pu,a,pa,ap⟩).1,(psat n).mpr ⟨a,ap,(tsat a n).mp h⟩⟩
  have df := ZF.finite_defined_image_l J Z hw cf τ ρ
    (fun a aC=>by obtain ⟨n,h⟩ := (sat a).mp ((cr a).mp aC).2; exact ⟨n,(tsat a n).mpr h⟩)
    (fun a _ n m h k=>by
      obtain ⟨u,y,pa,pu⟩ := (tsat a n).mp h
      obtain ⟨v,z,pb,pv⟩ := (tsat a m).mp k
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pa pb
      exact (kpair_injective_l W pu pv).2) image
  have nD {n y} (h:VpNativeAt p ξ n y) : W.mem n D := by
    obtain ⟨u,pu,a,pa,ap⟩ := h
    exact (dr n).mpr ⟨(typed ⟨u,pu,a,pa,ap⟩).1,(psat n).mpr ⟨a,ap,u,y,pa,pu⟩⟩
  obtain ⟨n,nD₀,max⟩ := ZF.finite_max_l J Z hw (hw.isOrdinal K) df (fun j jD=>((dr j).mp jD).1)
    ⟨n₀,nD h₀⟩
  obtain ⟨m,suc,mw⟩ := hw.1.2 n (((dr n).mp nD₀).1)
  have bound {j y} (h:VpNativeAt p ξ j y) : W.mem j m :=
    (suc j).mpr ((max j (nD h)).elim Or.inl (fun e=>.inr (e ▸ fun _=>Iff.rfl)))
  let α : Env W 3 := ⟨fun i=>[p,ξ,o].get i,fun _=>o⟩
  let ϕ : BinarySchema 3 := {code:=closedₛ vp_native_fill_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have ϕsat j y : ϕ.denote α j y↔VpNativeFillValue p ξ o j y := by
    simp only [ϕ,schema_eval]; exact vp_native_fill_value_sat_l Z.1 _ _ _ _ _ _
  have unique {j y z} (hy:VpNativeAt p ξ j y) (hz:VpNativeAt p ξ j z) : y=z := by
    obtain ⟨u,pu,uy⟩ := hy
    obtain ⟨v,pv,vz⟩ := hz
    obtain rfl := kpair_unique_l W Z.1 pu pv
    exact fn.1.1.2 u y z uy vz
  obtain ⟨s,sf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ϕ α (source:=m) (target:=ξ)
    (fun j jm=>by
      by_cases h:∃ y,VpNativeAt p ξ j y
      · obtain ⟨y,hy⟩ := h; exact ⟨y,(ϕsat j y).mpr (.inl hy)⟩
      · exact ⟨o,(ϕsat j o).mpr (.inr ⟨h,rfl⟩)⟩)
    (fun j _ y z hy hz=>by
      rcases (ϕsat j y).mp hy with hy|⟨hy,ye⟩ <;> rcases (ϕsat j z).mp hz with hz|⟨hz,ze⟩
      · exact unique hy hz
      · exact (hz ⟨y,hy⟩).elim
      · exact (hy ⟨z,hz⟩).elim
      · exact ye.trans ze.symm)
    (fun j y _ hy=>((ϕsat j y).mp hy).elim (fun h=>(typed h).2) (fun ⟨_,e⟩=>e.symm ▸ oξ))
  exact ⟨s,⟨m,mw,sf⟩,fun j y jy=>(read j y).mpr ⟨bound jy,(ϕsat j y).mpr (.inl jy)⟩⟩

#print axioms vp_native_row_total
end UltimateL.HODSeat.RelativeDegree.Vopenka
