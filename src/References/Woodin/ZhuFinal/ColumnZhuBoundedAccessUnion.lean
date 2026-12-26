import ColumnZhuBoundedAccess
import ColumnLowPayoffFamilyDescent
import ColumnZhuNonmaximalCodeUnion

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

include Z in
theorem zhu_access_prefix {A α Q x U V y:M.Domain} (oa:M.IsOrdinal α)
    (read:∀a,M.mem a Q↔M.mem a A∧M.mem a α)
    (su:Seed (M:=M) A x U) (sv:Seed (M:=M) Q x V) (yy:La_d V y):La_d U y:=by
  let L:=relativeModel Z U
  let W:=la_model_zf_l U Z su.transitive
  let A0:L.Domain:=⟨A,su.contains_left Z⟩
  let a0:L.Domain:=⟨α,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive oa⟩
  obtainₛ Q0,rq:=⟪v∈A0 | v∈a0⟫
  have qeq:Q0.val=Q:=by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro h
      have an:La_d U a:=la_transitive_l U (ZF.models_kpi_l Z) su.transitive Q0.property h
      exact (read a).mpr ((rq ⟨a,an⟩).mp h)
    · intro h
      obtain ⟨aa,al⟩:=(read a).mp h
      have an:La_d U a:=la_transitive_l U (ZF.models_kpi_l Z) su.transitive A0.property aa
      exact (rq ⟨a,an⟩).mpr ⟨aa,al⟩
  exact gh_real_seed_monotone_param Z su (qeq ▸ Q0.property) sv yy

include Z in
/-- A literal union of all bounded initial-parameter real relations.
Every row is a single pointwise reader, and every support is genuinely
nonmaximal in the original model. -/
theorem zhu_access_positive {w R θ A₀ T₀ κ A o z:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R) (seed:Seed (M:=M) A₀ R T₀)
    (all:∀x,La_d T₀ x) (empty:∀x,¬M.mem x o) (zw:M.mem z w)
    (det:∀γ,M.mem γ θ→OrdinalPullbackDetAt Z w γ R)
    (wk:M.mem w κ) (kt:M.mem κ θ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ)
    (nonmax:∀α Q,M.mem α κ→M.MemberSubset Q α→∃P,
      (∀a,M.mem a P→M.IsOrdinal a)∧∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x):
    ∃Y ρ,M.mem ρ θ∧GhOrdinaryProjection Z w ρ Y∧M.MemberSubset Y R∧
      ∀t x y,M.mem t R→M.mem x R→M.mem y R→GhSplit Z w t x y→
        (M.mem t Y↔∃U,Seed (M:=M) A x U∧La_d U y):=by
  obtainₛ Pow,pw:=⟪𝒫(A)⟫
  obtainₛ (point) FS,sf,sr:=⟪i∈κ ↦ Q∈Pow | ∀a,a∈Q↔a∈A∧a∈i⟫ using J
  case value =>
    intro i _
    obtainₛ Q,qr:=⟪a∈A | a∈i⟫
    exact ⟨Q,(pw Q).mpr (fun a aq=>((qr a).mp aq).1),qr,
      fun Q' q'=>Z.1.eq_of_same_members _ _ fun a=>(qr a).trans (q' a).symm⟩
  obtain ⟨FA,CA,af,ar⟩:=low_payoff_family Z (R:=R) sf zhuRelAccessFormula zhu_rel_access_closed
  obtainₛ Ran,rr:=⟪ranₛ(FA)⟫ using J
  obtainₛ Y,yr:=⟪⋃Ran⟫
  have union t:M.mem t Y↔∃i B,Rd_entry_d i B FA∧M.mem t B:=by
    constructor
    · intro h
      obtain ⟨B,bR,tb⟩:=(yr t).mp h
      obtain ⟨i,ib⟩:=(rr B).mp bR
      exact ⟨i,B,ib,tb⟩
    · rintro ⟨i,B,ib,tb⟩
      exact (yr t).mpr ⟨B,(rr B).mpr ⟨i,ib⟩,tb⟩
  have src i (ik:M.mem i κ):∃Q B P,Rd_entry_d i Q FS∧Rd_entry_d i B FA∧
      (∀a,M.mem a Q→M.IsOrdinal a)∧(∀a,M.mem a P→M.IsOrdinal a)∧
      (¬∃c,M.mem c R∧∀x,M.mem x R→RelLe (M:=M) o c x→RelativeIncl (M:=M) R P Q x)∧
      M.MemberSubset B R∧(∃t,M.mem t B)∧∃φ:Formula 1 2,φ.FreeClosed∧∀t,M.mem t R→
        (M.mem t B↔Formula.satisfies (⟨fun j=>[Q,t].get j,fun _=>Q⟩:Env M 2) (vpPay_m φ)):=by
    obtain ⟨Q,_,iq⟩:=sf.2.2 i ik
    obtain ⟨B,_,ib⟩:=af.2.2 i ik
    have qr:=((sr i Q).mp iq).2
    obtain ⟨P,po,no⟩:=nonmax i Q ik (fun a aq=>((qr a).mp aq).2)
    have br:=ar i Q B iq ib
    obtain ⟨r,rf,_⟩:=ZF.exists_constantFunction Z J (source:=w) zw
    have rR:M.mem r R:=(real.2 _).mpr rf
    obtain ⟨t,tr,sp⟩:=gh_split_pair Z real rR rR
    obtain ⟨U,su⟩:=seed_exists Z Q r
    have pt:Formula.satisfies (⟨fun j=>[Q,t].get j,fun _=>Q⟩:Env M 2) (vpPay_m zhuRelAccessFormula):=
      (zhu_rel_access_payoff Z real tr sp).mpr ⟨U,su,su.contains_right Z⟩
    refine ⟨Q,B,P,iq,ib,fun a aq=>reg.isCardinal.1.mem (sub a ((qr a).mp aq).1),po,?_,
      fun t tb=>((br t).mp tb).1,⟨t,(br t).mpr ⟨tr,pt⟩⟩,zhuRelAccessFormula,zhu_rel_access_closed,?_⟩
    · rintro ⟨c,cr,h⟩
      exact no c cr (h c cr (rel_le_refl Z o c))
    · intro t tr
      exact (br t).trans (and_iff_right tr)
  obtain ⟨ρ,rt,tree⟩:=vp_nonmaximal_code_union_projection Z real ad dc th sub0 seed all kt empty det sf af src union
  refine ⟨Y,ρ,rt,tree,?_,?_⟩
  · intro t ty
    obtain ⟨i,B,ib,tb⟩:=(union t).mp ty
    obtain ⟨Q,_,iq⟩:=sf.2.2 i (af.input_mem_of_pairMember ib)
    exact ((ar i Q B iq ib t).mp tb).1
  · intro t x y tr xr yR sp
    constructor
    · intro h
      obtain ⟨i,B,ib,tb⟩:=(union t).mp h
      have ik:=af.input_mem_of_pairMember ib
      obtain ⟨Q,_,iq⟩:=sf.2.2 i ik
      have qr:=((sr i Q).mp iq).2
      obtain ⟨V,sv,yv⟩:=(zhu_rel_access_payoff Z real tr sp).mp ((ar i Q B iq ib t).mp tb).2
      obtain ⟨U,su⟩:=seed_exists Z A x
      exact ⟨U,su,zhu_access_prefix Z (reg.isCardinal.1.mem ik) qr su sv yv⟩
    · rintro ⟨U,su,yu⟩
      obtain ⟨i,Q,V,β,D,ik,qr,sv,bk,lev,yd⟩:=zhu_relative_bounded_seed Z real.1 wk reg sub
        (fn0_of_function_l K ((real.2 _).mp xr)) (fn0_of_function_l K ((real.2 _).mp yR)) su yu
      obtain ⟨Q',_,iq⟩:=sf.2.2 i ik
      have eq:Q'=Q:=Z.1.eq_of_same_members _ _ fun a=>(((sr i Q').mp iq).2 a).trans (qr a).symm
      obtain rfl:=eq
      obtain ⟨B,_,ib⟩:=af.2.2 i ik
      exact (union t).mpr ⟨i,B,ib,(ar i Q' B iq ib t).mpr ⟨tr,
        (zhu_rel_access_payoff Z real tr sp).mpr ⟨V,sv,β,D,lev,yd⟩⟩⟩

#print axioms zhu_access_prefix
#print axioms zhu_access_positive
end UltimateL.RouteCol
