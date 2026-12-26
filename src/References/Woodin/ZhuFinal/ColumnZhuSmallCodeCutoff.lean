import UBFixedPresentedCutoff
import ColumnPresentedDegreeNonmaximal
import UBStrongCodeSuslin
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.RouteUniform UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_presented_packet_nonmaximal {w R θ η z f g S:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (ord:M.IsOrdinal η) (ne:∃u,M.mem u η) (ps:M.MemberSubset S η)
    (norm:GhPresentedNorm Z w R θ η):
    ∃P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x,M.mem x R→¬RelativeIncl (M:=M) R P S x := by
  obtain ⟨κ,kc,ηk,wk,_,kn⟩ := presented_first_large Z real ad dc th ord ne norm
  obtain ⟨ν,vc,kv,wv,_,vn⟩ := presented_first_large Z real ad dc th kc.1 ⟨w,wk⟩ kn
  have inf : M.IsInfiniteCardinal I w κ := ⟨kc,ZF.exists_inclusionInjection Z I (kc.1.transitive.memberSubset wk)⟩
  exact vp_presented_seed_nonmaximal Z real ad dc th ze zw idx inf vc kv wv
    (fun a ha=>kc.1.transitive η ηk a (ps a ha)) vn

include Z in
/-- A single actual non-SCS pointwise ordinal code below Theta already
bounds the entire presented norm spectrum, without a Wadge successor
coding or a principal support-minimization premise. -/
theorem vp_non_scs_code_cutoff {w R θ μ z f g S A:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (det:∀η,M.mem η θ→OrdinalPullbackDetAt Z w η R)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (mθ:M.mem μ θ) (ps:M.MemberSubset S μ) (ar:M.MemberSubset A R)
    (bad:¬GhTwoSuslin Z w R A) (φ:Formula 1 2) (cl:φ.FreeClosed)
    (pay:∀y,M.mem y R→(M.mem y A↔Formula.satisfies
      (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))):
    ∃ δ,M.mem δ θ∧M.IsLimitCardinal I δ∧M.MemberSubset δ μ∧M.mem w δ∧
      (∀η,M.IsOrdinal η→(∃u,M.mem u η)→(GhPresentedNorm Z w R θ η↔M.mem η δ))∧
      (¬∃F,M.IsSetFunctionFromTo I F w δ∧∀a,M.mem a δ→∃i η,M.mem i w∧Rd_entry_d i η F∧M.mem a η)∧
      ∀η Q,M.mem η δ→M.MemberSubset Q η→∃P,(∀a,M.mem a P→M.IsOrdinal a)∧
        ∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x := by
  have om:=th.1.mem mθ
  have bound η (oe:M.IsOrdinal η) (norm:GhPresentedNorm Z w R θ η):M.mem η μ := by
    have ne:∃u,M.mem u η:=by
      obtain ⟨x,xf,_⟩:=ZF.exists_constantFunction Z I (source:=w) zw
      obtain ⟨F,Y,fn,_,_,_⟩:=norm
      obtain ⟨a,ae,_⟩:=fn.2.2 x ((real.2 x).mpr xf)
      exact ⟨a,ae⟩
    rcases KP.ordinal_trichotomy_l K oe om with eq|lt|gt
    · have sub:M.MemberSubset S η:=eq.symm ▸ ps
      obtain ⟨P,po,no⟩:=vp_presented_packet_nonmaximal Z real ad dc th ze zw idx oe ne sub norm
      exact (bad (vp_nonmaximal_code_scs Z real ad dc th det ze (fun a h=>om.mem (ps a h)) po
        (fun ⟨c,cr,all⟩=>no c cr (all c cr (rel_le_refl Z z c))) ar φ cl pay)).elim
    · exact lt
    · have sub:M.MemberSubset S η:=fun a ha=>oe.transitive μ gt a (ps a ha)
      obtain ⟨P,po,no⟩:=vp_presented_packet_nonmaximal Z real ad dc th ze zw idx oe ne sub norm
      exact (bad (vp_nonmaximal_code_scs Z real ad dc th det ze (fun a h=>om.mem (ps a h)) po
        (fun ⟨c,cr,all⟩=>no c cr (all c cr (rel_le_refl Z z c))) ar φ cl pay)).elim
  obtain ⟨δ,card,ds,wd,sp,noc⟩:=vp_presented_cutoff_under_bound Z real ad dc th om bound
  have dθ:=ordinal_down_l K card.1.1 th.1 ds mθ
  refine ⟨δ,dθ,card,ds,wd,sp,noc,?_⟩
  intro η Q ed sub
  obtain ⟨ν,νd,vc,ev⟩:=card.2 η ed
  have ne:∃a,M.mem a ν:=⟨η,ev⟩
  exact vp_presented_packet_nonmaximal Z real ad dc th ze zw idx vc.1 ne
    (fun a aq=>vc.1.transitive η ev a (sub a aq)) ((sp ν vc.1 ne).mpr νd)

#print axioms vp_presented_packet_nonmaximal
#print axioms vp_non_scs_code_cutoff
end UltimateL.RouteCol
