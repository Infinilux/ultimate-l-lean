import UBFixedPresentedTruncate
import PresentedOmegaLimit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.UBScaleSource UltimateL.RouteUniform
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000
include Z in
/-- The actual least missing nonzero presented length exists under any
ordinal upper bound on presented lengths. It is an uncountable limit
cardinal with no countable cofinal sequence. In particular, when the
bound is the true least support k of an omitted fixed graph, this cut
lies below or at k. No positive Suslin boundary is assumed. -/
theorem vp_presented_cutoff_under_bound {w R θ k:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ok:M.IsOrdinal k) (bound:∀η,M.IsOrdinal η→GhPresentedNorm Z w R θ η→M.mem η k):
    ∃ κ,M.IsLimitCardinal I κ∧M.MemberSubset κ k∧M.mem w κ∧
      (∀η,M.IsOrdinal η→(∃a,M.mem a η)→(GhPresentedNorm Z w R θ η↔M.mem η κ))∧
      ¬∃ F,M.IsSetFunctionFromTo I F w κ∧∀a,M.mem a κ→∃i η,M.mem i w∧Rd_entry_d i η F∧M.mem a η := by
  obtainₛ D,dr:=⟪η∈k | GhPresentedNorm(w,R,θ,η)⟫ using I
  obtainₛ κ,un:=⟪⋃D⟫
  have oκ:M.IsOrdinal κ:=Structure.IsOrdinal.of_union K un (fun η h=>ok.mem ((dr η).mp h).1)
  have sub:M.MemberSubset κ k:=fun a h=>by
    obtain ⟨η,hη,aη⟩:=(un a).mp h
    exact ok.transitive _ ((dr η).mp hη).1 _ aη
  have nonzero η (norm:GhPresentedNorm Z w R θ η):∃a,M.mem a η:=by
    obtain ⟨z,ze,zw⟩:=real.1.1.1
    obtain ⟨x,xf,_⟩:=ZF.exists_constantFunction Z I (source:=w) zw
    obtain ⟨F,Y,fn,onto,p,read⟩:=norm
    obtain ⟨a,aη,_⟩:=fn.2.2 x ((real.2 x).mpr xf)
    exact ⟨a,aη⟩
  have below η (oη:M.IsOrdinal η) (norm:GhPresentedNorm Z w R θ η):M.mem η κ:=by
    obtain ⟨c,cc,ηc,wc,cθ,cp⟩:=presented_first_large Z real ad dc th oη (nonzero η norm) norm
    exact (un η).mpr ⟨c,(dr c).mpr ⟨bound c cc.1 cp,cp⟩,ηc⟩
  have exactness η (oη:M.IsOrdinal η) (ne:∃a,M.mem a η):GhPresentedNorm Z w R θ η↔M.mem η κ:=by
    refine ⟨below η oη,?_⟩
    intro h
    obtain ⟨a,aD,ηa⟩:=(un η).mp h
    exact vp_presented_truncate Z real ad dc th (ok.mem ((dr a).mp aD).1) ηa ne ((dr a).mp aD).2
  have wκ:=below w (real.1.isOrdinal K) (presented_omega_norm Z real ad dc th)
  have wide a (aκ:M.mem a κ):∃c,M.mem c κ∧M.IsCardinal I c∧M.mem a c:=by
    obtain ⟨η,ηD,aη⟩:=(un a).mp aκ
    obtain ⟨hc,p⟩:=(dr η).mp ηD
    have oη:=ok.mem hc
    obtain ⟨c,card,ηc,wc,cθ,cp⟩:=presented_first_large Z real ad dc th oη (nonzero η p) p
    exact ⟨c,below c card.1 cp,card,card.1.transitive _ ηc _ aη⟩
  have cardκ:M.IsCardinal I κ:=by
    refine ⟨oκ,?_⟩
    intro a aκ eq
    obtain ⟨c,cκ,card,ac⟩:=wide a aκ
    obtain ⟨f,fi⟩:=eq.symm Z I
    obtain ⟨g,gi⟩:=ZF.exists_inclusionInjection Z I (oκ.transitive.memberSubset cκ)
    have ca:M.CardinalLessOrEqual I c a:=ZF.exists_compositionInjection Z I gi fi.1
    obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset ac)
    exact card.2 a ac (ZF.equinumerous_of_cardinalLessOrEqual Z I ⟨h,hi⟩ ca)
  refine ⟨κ,⟨cardκ,wide⟩,sub,wκ,exactness,?_⟩
  rintro ⟨F,fn,cof⟩
  obtainₛ (point) G,gf,gr:=⟪i∈w ↦ b∈κ | ∃η∈κ,rd_entry0_sat_l(i,η,F)∧
    (((∃a∈η,a=a)∧b=η)∨((∀a∈η,a≠a)∧b=w))⟫ using I
  case value =>
    intro i iw
    obtain ⟨η,eκ,ie⟩:=fn.2.2 i iw
    by_cases ne:∃ a,M.mem a η
    · obtain ⟨a,ae⟩:=ne
      refine ⟨η,eκ,⟨η,eκ,ie,.inl ⟨⟨a,ae,rfl⟩,rfl⟩⟩,?_⟩
      rintro b ⟨η',e'κ,ie',h⟩
      obtain rfl:=fn.1.2 _ _ _ ie' ie
      exact h.elim (fun k=>k.2.symm) (fun k=>(k.1 a ae rfl).elim)
    · refine ⟨w,wκ,⟨η,eκ,ie,.inr ⟨fun a ae _=>(ne ⟨a,ae⟩).elim,rfl⟩⟩,?_⟩
      rintro b ⟨η',e'κ,ie',h⟩
      obtain rfl:=fn.1.2 _ _ _ ie' ie
      exact h.elim (fun k=>by obtain ⟨a,ae,_⟩:=k.1;exact (ne ⟨a,ae⟩).elim) (fun k=>k.2.symm)
  have each i b (h:Rd_entry_d i b G):GhPresentedNorm Z w R θ b:=by
    obtain ⟨iw,η,eκ,ie,hit⟩:=(gr i b).mp h
    rcases hit with ⟨⟨a,ae,_⟩,e⟩|⟨_,e⟩
    · subst b
      exact (exactness η (oκ.mem eκ) ⟨a,ae⟩).mpr eκ
    · subst b
      exact presented_omega_norm Z real ad dc th
  have pc:=presented_countable_cofinal Z real ad dc th oκ ⟨w,wκ⟩ gf
    (fun a aκ=>by
      obtain ⟨i,η,iw,ie,ae⟩:=cof a aκ
      exact ⟨i,η,iw,(gr i η).mpr ⟨iw,η,fn.output_mem_of_pairMember ie,ie,.inl ⟨⟨a,ae,rfl⟩,rfl⟩⟩,ae⟩)
    each
  exact KP.mem_irrefl_d K κ (below κ oκ pc)
#print axioms vp_presented_cutoff_under_bound
end UltimateL.RouteCol
