import ColumnFixedBaseLayer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

/-- Actual Larson 9.6.5. The real relative constructibility degrees
for S and its fixed invariant ordinal image are identical. This is a
ground proof via bounded degree-ultrafilters of L(S,x), not a claim
that an ambient generic exists. Both directions transfer actual
Jensen certificates through native Mostowski collapses and closed
bounded Los; the reverse uses literal old-real preservation. -/
theorem fixed_code_degree_equivalence {w R S γ Y I δ k U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (tab : VpRankTable Z R S γ Y I δ k) (code : VpCodeImage (M:=M) R S I δ k U) :
    ∀ x y,M.mem x R→M.mem y R→(RelLe S y x ↔ RelLe U y x) := by
  intro x y xr yr
  obtain ⟨D,deg⟩ := relative_degree_space Z R S
  obtain ⟨H,martin⟩ := relative_martin_exists Z R S D
  have ultra := relative_martin_maximal Z real ad deg martin
  have cc := relative_martin_complete Z real dc deg martin
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have oo := Structure.IsOrdinal.of_no_members oe
  have og := wg o ow
  obtain ⟨p,pair⟩ := J.total S x
  obtain ⟨S₀,seed⟩ := seed_exists Z S x
  obtain ⟨U₀,useed⟩ := seed_exists Z U x
  obtain ⟨t,ts⟩ := finite_seed_exists Z S x γ
  obtain ⟨tStar,tstar⟩ := finite_seed_exists Z U x δ
  have tU := finite_seed_in_relative Z seed oγ ts
  have tst := finite_seed_transitive Z xf oγ wg sg ts
  have wδ : M.MemberSubset w δ := fun a aw=>vp_rank_base_covered Z real oγ tab a (wg a aw)
  have uδ : M.MemberSubset U δ := fun a au=>((code a).mp au).1
  have tStart := finite_seed_transitive Z xf tab.ordinal wδ uδ tstar
  have tStarU := finite_seed_in_relative Z useed tab.ordinal tstar
  have sx : La_d tStar U := la_transitive_l tStar (ZF.models_kpi_l Z) tStart (la_seed_l tStar (ZF.models_kpi_l Z))
    ((finite_seed_read Z tstar U).mpr (.inr (.inr (.inr (.inl rfl)))))
  have xx : La_d tStar x := la_transitive_l tStar (ZF.models_kpi_l Z) tStart (la_seed_l tStar (ZF.models_kpi_l Z))
    ((finite_seed_read Z tstar x).mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
  refine (rel_le_seed Z seed).trans ((?_ : La_d S₀ y ↔ La_d U₀ y).trans (rel_le_seed Z useed).symm)
  constructor
  · intro yU
    obtain ⟨b,bU,cert⟩ := finite_seed_local_la0 Z seed oγ ts tst yU
    obtain ⟨V,tr,vu,vo,wV,sV,xV,γV,tV,oV,yV,bV⟩ := fixed_base_layer Z real.1 ord xf seed pair oγ oo tU yU bU
    obtain ⟨X,space⟩ := ZF.exists_functionSpace Z J D V
    obtain ⟨Q,h,B,read⟩ := fixed_degree_collapse Z real.1 dc ultra cc space tr oV vo
    have align := fixed_degree_align Z real deg martin ultra cc space tr vo read oV og oγ sg wV sV xV γV tV xr tab code ts tstar
    have ht := fixed_forward_membership Z ultra space tr oV vo read align yV yr bV cert
    exact la_seed_mono_l Z useed.transitive tStarU ht
  · intro yU
    have ht := seed_mono_both Z useed sx xx tStart yU
    obtain ⟨ξ,C,lev,yC⟩ := ht
    obtain ⟨η,oη,γη,ξη⟩ := fixed_larger_ordinal Z oγ lev.1
    obtain ⟨Y',space'⟩ := ZF.exists_functionSpace Z J R η
    have oη' : M.mem o η := oη.transitive γ γη o og
    obtain ⟨I',δ',k',tab'⟩ := vp_rank_table_exists Z real ad dc space' oη ⟨o,oη'⟩
    have ξδ' := vp_rank_base_covered Z real oη tab' ξ ξη
    have ηU := la_ordinal_l S₀ (ZF.models_kpi_l Z) seed.transitive oη
    obtain ⟨V₀,tr₀,vu₀,vo₀,wV₀,sV₀,xV₀,γV₀,tV₀,oV₀,ηV₀,_⟩ :=
      fixed_base_layer Z real.1 ord xf seed pair oγ oo tU ηU ηU
    obtain ⟨V,tr,vu,vo,dv,data⟩ := fixed_level_carrier Z real.1 ord xf seed pair tU oη (D:=V₀)
    have inc a (av : M.mem a V₀) : M.mem a V := dv a av (vu₀ a av)
    have oV := inc o oV₀
    obtain ⟨X,space⟩ := ZF.exists_functionSpace Z J D V
    obtain ⟨Q,h,B,read⟩ := fixed_degree_collapse Z real.1 dc ultra cc space tr oV vo
    have align := fixed_degree_align Z real deg martin ultra cc space tr vo read oV og oγ sg
      (inc w wV₀) (inc S sV₀) (inc x xV₀) (inc γ γV₀) (inc t tV₀) xr tab code ts tstar
    obtain ⟨C',cB,lev'⟩ := fixed_level_transfer Z deg martin ultra space tr oV vo read align oη oη'
      (fun a aη=>tr η (inc η ηV₀) a aη) tab' data ξδ'
    have eq := ja_value_unique_l tStar (ZF.models_kpi_l Z) lev.2 lev'.2
    have yB := read.trans C' cB y (eq ▸ yC)
    exact vu y (align.old_real y yB yr)

#print axioms fixed_code_degree_equivalence
end UltimateL.RouteCol
