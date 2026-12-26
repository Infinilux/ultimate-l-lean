import UBEffectiveRankedHullFinal
import UBEffectiveZhuMeasure
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.RouteA UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 4000000

include Z in
/-- Countably generated frame in a genuine ZFC factor. In particular the fixed
base H is countable there, not V_ω^+, which need not be countable. -/
theorem eff_actual_counted_frame (AC:M.Models ZFC) {w:M.Domain}(hw:M.IsOmega w):
    ∃ S H F E L R N, M.TransitiveSet S∧Rd_closure_d S H∧M.CardinalLessOrEqual J H w∧
      EffGameBase Z w H F E L R∧M.mem N H∧Npair_d J w N:=by
  have wc:M.CardinalLessOrEqual J w w:=ZF.exists_inclusionInjection Z J (fun _ h=>h)
  have wh:HCActual w w:=gh_counted_subset Z hw (hw.isOrdinal K).transitive wc (fun _ h=>h)
  obtain ⟨F,fs⟩:=ZF.fseq_space_exists_l J Z hw w
  have fc:=ZF.countable_fseq_l J Z hw wc fs
  have fh (s:M.Domain)(sf:M.mem s F):HCActual w s:=by
    obtain ⟨n,nw,fn⟩:=(fs s).mp sf
    have nc:=ZF.exists_inclusionInjection Z J ((hw.isOrdinal K).transitive.memberSubset nw)
    exact hc_actual_function AC hw nc fn (fun i ni=>hc_nat AC hw (hw.transitive K n nw i ni))
      (fun _ a ea=>hc_nat AC hw (fn.output_mem_of_pairMember ea))
  have fH:=hc_countable_set AC hw fc fh
  obtain ⟨E,en⟩:=gs_number_exists_l J Z hw fs
  have eh:=hc_actual_function AC hw fc en.function.1 fh
    (fun _ n sn=>hc_nat AC hw (en.function.1.output_mem_of_pairMember sn))
  obtain ⟨L,R,turns⟩:=turns_exist Z hw
  have lh:=actual_real_hc_zf Z hw (fn0_of_function_l K turns.left.1)
  have rh:=actual_real_hc_zf Z hw (fn0_of_function_l K turns.right.1)
  obtain ⟨N,np⟩:=npair_exists_l J Z hw
  obtain ⟨Q,qp,nf⟩:=np
  have qc:=ZF.countable_product_l J Z hw wc wc qp
  have nh:HCActual w N:=hc_actual_function AC hw qc nf.1.1 (fun p pq=>by
    obtain ⟨a,aw,b,bw,pair⟩:=(qp p).mp pq
    exact vp_hc_pair_zf Z hw (hc_nat AC hw aw) (hc_nat AC hw bw) pair)
    (fun _ n e=>hc_nat AC hw (nf.1.1.output_mem_of_pairMember e))
  obtainₛ B,br:=⟪{w,F}⟫
  have bh:=vp_hc_unordered_pair_zf Z hw wh fH br
  obtainₛ C,cr:=⟪{E,L}⟫
  have ch:=vp_hc_unordered_pair_zf Z hw eh lh cr
  obtainₛ D,dr:=⟪{R,N}⟫
  have dh:=vp_hc_unordered_pair_zf Z hw rh nh dr
  obtainₛ U,ur:=⟪{B,C}⟫
  have uh:=vp_hc_unordered_pair_zf Z hw bh ch ur
  obtainₛ V,vr:=⟪{U,D}⟫
  obtain ⟨S,h,tr,vs,hf,hi⟩:=vp_hc_unordered_pair_zf Z hw uh dh vr
  have sc:M.CardinalLessOrEqual J S w:=⟨h,fn0_function_l K hf,fun a b i ai bi=>hi a
    (hf.bound_l ai).1 b (hf.bound_l bi).1 i (hf.bound_l ai).2 ai bi⟩
  have us:=tr V vs U ((vr U).mpr (.inl rfl))
  have ds:=tr V vs D ((vr D).mpr (.inr rfl))
  have bs:=tr U us B ((ur B).mpr (.inl rfl))
  have cs:=tr U us C ((ur C).mpr (.inr rfl))
  have ws:=tr B bs w ((br w).mpr (.inl rfl))
  have fS:=tr B bs F ((br F).mpr (.inr rfl))
  have eS:=tr C cs E ((cr E).mpr (.inl rfl))
  have lS:=tr C cs L ((cr L).mpr (.inr rfl))
  have rS:=tr D ds R ((dr R).mpr (.inl rfl))
  have nS:=tr D ds N ((dr N).mpr (.inr rfl))
  obtain ⟨H,cl⟩:=rd_closure_exists_l P S
  have hh:=rd_closure_transitive_l P tr cl
  have ⟨rud,sub,min⟩:=rd_closure_spec_l P cl
  obtain ⟨J',lev⟩:=ja_value_exists_l (S:=S) P w
  have stage:Ja_d (M:=M) S w J':=⟨hw.isOrdinal K,lev⟩
  have jc:=UltimateL.Intro.Remark44.Bounded.plain_jensen_limit_rud Z (hw.isLimitOrdinal K) stage
  have hsub:=min J' jc (ja_seed_l S P lev)
  have cnt:=ja_countable_l AC hw tr (hw.isOrdinal K) sc ((ZF.exists_identityBijection Z J w).imp fun _ h=>h.1) lev
  obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J hsub
  obtain ⟨j,jj⟩:=cnt
  exact ⟨S,H,F,E,L,R,N,tr,cl,ZF.exists_compositionInjection Z J ii jj,
    ⟨hh,rud,sub w ws,sub F fS,sub E eS,sub L lS,sub R rS,fs,en,turns⟩,sub N nS,⟨Q,qp,nf⟩⟩

#print axioms eff_actual_counted_frame
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
