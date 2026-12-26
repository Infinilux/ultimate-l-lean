import RouteFLowFrame
import UltimateL_WoodinGHHullOmega
import UltimateL_WoodinGHCountableRootDecoder
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
import UltimateL_WoodinGHFamilyAlternatives


namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


local_alias "P₀" => ZF.models_kpi_l Z


private theorem rank_frame_envelope {w U C α X : M.Domain} (hw : M.IsOmega w) (rank : V_d J α X) :
    ∃ Y, M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.MemberSubset U Y ∧ M.MemberSubset C Y ∧ Vr_d Y α X := by
  obtain ⟨ell,lim,al⟩ := kp_ordinal_limit_above_l K (ZF.separates_l Z) hw (v_ordinal_l J rank)
  obtain ⟨L,rL⟩ := ZF.v_exists_l J Z lim.1
  obtain ⟨B,F,_,_,cert,_⟩ := vr_source_l Z rL lim al rank
  obtainₛ P,pair := ⟪{U,C}⟫
  obtainₛ Q,qr := ⟪{B,F}⟫
  obtainₛ T,tp := ⟪{P,Q}⟫
  obtain ⟨_,V,rV,tv⟩ := ZF.v_cover_l J Z T
  have tr := v_transitive_l J rV
  have pv := tr T tv P ((tp P).mpr (.inl rfl))
  have qv := tr T tv Q ((tp Q).mpr (.inr rfl))
  obtain ⟨Y,jy⟩ := ja_value_exists_l V P₀ w
  have lev : Ja_d (M:=M) V w Y := ⟨hw.isOrdinal K,jy⟩
  have limw := hw.isLimitOrdinal K
  have ty := ja_transitive_l V P₀ tr jy
  have inc := ty V (gh_club_seed_inside Z limw lev)
  exact ⟨Y,ty,plain_jensen_limit_rud Z limw lev,ty U (inc U (tr P pv U ((pair U).mpr (.inl rfl)))),
    ty C (inc C (tr P pv C ((pair C).mpr (.inr rfl)))),
    B,F,inc B (tr Q qv B ((qr B).mpr (.inl rfl))),inc F (tr Q qv F ((qr F).mpr (.inr rfl))),fun t _ => cert t⟩

set_option maxHeartbeats 2400000 in
theorem low_original_presented_graph {w R θ f g x S A b U q α X E : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S b U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (frame : GhCutFrame Z U w q x α X E) (suc : M.SuccessorOf α w) :
    ∃ D, GhPresented Z w R θ D ∧ GhFixedGoal (M:=M) x f g D R := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  have lim := (gh_native_jensen_ready_height Z lev tu su ready).1
  have wb := gh_native_ready_above_omega Z real seed lev tu su ready
  have save := frame
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,rel,_,_,_,_,space,_⟩ := save
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  obtain ⟨rx,_,_⟩ := low_actual_spaces Z real seed lim lev wb xu rel suc space rv
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨o,zero⟩ := KP.exists_empty K
  obtain ⟨T,t⟩ := seed_exists Z o R
  have or' : M.MemberSubset o R := fun y h => (zero y h).elim
  have po := gh_presented_empty Z real ad dc th zero
  obtain ⟨C,lc⟩ := ja_value_exists_l T P₀ κ
  have level : Ja_d (M:=M) T κ C := ⟨hart.1,lc⟩
  obtain ⟨Y,ty,ry,uy,cy,rY⟩ := rank_frame_envelope Z (U:=U) (C:=C) real.1 rx
  have fr := low_frame_lift Z real seed lim lev wb frame suc uy rY
  obtain ⟨_,_,_,hit⟩ := gh_hf_frame Z real wk reg or' t level ty ry cy fr suc
  obtain ⟨H,hc,club⟩ := gh_club_fixed_hit Z real wk reg or' t level hit
  obtain ⟨i,ih,_⟩ := hc.2 w wk
  have ik := hc.1.1 i ih
  obtain ⟨L,lL⟩ := ja_value_exists_l T P₀ i
  have ll : Ja_d (M:=M) T i L := ⟨hart.1.mem ik,lL⟩
  obtain ⟨_,ready',_,_,_,root⟩ := club i ih L ll
  obtain ⟨D,P,F,p,wf,edge,ee,anchor⟩ := gh_presented_all_countable_jensen_levels Z real ad dc th idx or' t po ll ((hart.2 i ll.1).mp ik)
  have dr : M.MemberSubset D R := by
    obtain ⟨_,_,_,_,_,_,read⟩ := p
    exact fun y h => ((read y).mp h).1
  exact ⟨D,p,gh_trace_of_native_decoder_data Z real dc idx xr dr decode decode_closed
    ⟨P,L,F,o,T,wf,edge,ee,anchor,or',t,ready',root⟩⟩

theorem marked_gap_forces_high_original_decoder {w R θ I f g x S A b U q α X E : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g)
    (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S b U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (frame : GhCutFrame Z U w q x α X E) : ¬M.SuccessorOf α w := by
  intro suc
  obtain ⟨D,p,yes⟩ := low_original_presented_graph Z gap.real gap.ad gap.dc gap.theta gap.idx gap.xr seed lev su ready frame suc
  exact gap.miss ⟨decode,decode_closed,D,yes,p⟩

#print axioms rank_frame_envelope
#print axioms low_original_presented_graph
#print axioms marked_gap_forces_high_original_decoder
end UltimateL.RouteA
