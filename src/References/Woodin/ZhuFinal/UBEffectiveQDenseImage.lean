import UBEffectiveQDenseSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z ZE in
theorem eff_q_prefix_image (e:FullMap M E)
    {w R F NP T s U:M.Domain}(typed:∀y,M.mem y R→M.IsSetFunctionFromTo J y w w)
    (np:Npair_d J w NP):
    EffQPrefixGood Z R F NP T s U↔
      EffQPrefixGood ZE (e.map R) (e.map F) (e.map NP) (e.map T) (e.map s) (e.map U):=by
  constructor
  · intro h y yr hit
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    obtain ⟨x,xr,t,tr,rp,br,st⟩:=h y0 yr0 ((eff_analytic_at_typed_image ZE Z e typed np yr0).mpr hit)
    exact ⟨e.map x,e.mem.mpr xr,e.map t,e.mem.mpr tr,
      vp_rp_image ZE Z e np (typed y0 yr0) (typed x xr) rp,
      (vp_branch_image_iff e).mp br,(image_subset_iff_l e.map e.inj e.full).mpr st⟩
  · intro h y yr hit
    obtain ⟨x,xr,t,tr,rp,br,st⟩:=h (e.map y) (e.mem.mpr yr)
      ((eff_analytic_at_typed_image ZE Z e typed np yr).mp hit)
    obtain ⟨x0,xr0,rfl⟩:=(e.full R x).mp xr
    obtain ⟨t0,tr0,rfl⟩:=(e.full R t).mp tr
    obtain ⟨q,qf,pair⟩:=rp_exists_l J Z np (typed y yr) (typed x0 xr0)
    have eq:e.map q=e.map t0:=rp_unique_l JE ZE.1 (vp_rp_image ZE Z e np (typed y yr) (typed x0 xr0) pair) rp
    exact ⟨x0,xr0,t0,tr0,e.inj eq ▸ pair,(vp_branch_image_iff e).mpr br,(image_subset_iff_l e.map e.inj e.full).mp st⟩

include Z ZE in
theorem eff_q_step_image (e:FullMap M E)
    {w F s t:M.Domain}(hw:M.IsOmega w)(space:Fseq_space_d J w w F)
    (sf:M.mem s F)(tf:M.mem t F):
    Step_d J w s t↔Step_d JE (e.map w) (e.map s) (e.map t):=by
  obtain ⟨n,nw,sn⟩:=(space s).mp sf
  obtain ⟨m,mw,tm⟩:=(space t).mp tf
  have hw':=image_omega_kp_l e.map e.inj e.full Z KE hw
  have sn':=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sn
  have tm':=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full tm
  exact (tree_step_iff_l J Z hw nw mw sn tm).trans
    ((and_congr (image_successor_iff_l K ZE.1 e.map e.inj e.full)
      (image_subset_iff_l e.map e.inj e.full).symm).trans
      (tree_step_iff_l JE ZE hw' (e.mem.mpr nw) (e.mem.mpr mw) sn' tm').symm)

include Z ZE in
/-- All old-code density quantification is over the literal old
real and condition carriers. Each inner effective test is itself
absolute for full maps, even with new ambient reals or ordinal
heights. -/
theorem eff_Q_dense_image (e:FullMap M E)
    {w R H F NP Q V:M.Domain}(hw:M.IsOmega w)
    (typed:∀y,M.mem y R→M.IsSetFunctionFromTo J y w w)
    (np:Npair_d J w NP)(space:Fseq_space_d J w w F):
    EffQDenseTests Z w R H F NP Q V↔
      EffQDenseTests ZE (e.map w) (e.map R) (e.map H) (e.map F) (e.map NP) (e.map Q) (e.map V):=by
  have entry a b:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 a b V
  constructor
  · rintro ⟨cone,pref,digit⟩
    refine ⟨?_,?_,?_⟩
    · intro c cr U uq
      obtain ⟨c0,cr0,rfl⟩:=(e.full R c).mp cr
      obtain ⟨U0,uq0,rfl⟩:=(e.full Q U).mp uq
      obtain ⟨T,tq,tu,good⟩:=cone c0 cr0 U0 uq0
      refine ⟨e.map T,e.mem.mpr tq,(entry T U0).mp tu,fun y yr hy=>?_⟩
      obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
      exact (vp_rud_le_image ZE Z e).mp (good y0 yr0 ((eff_analytic_at_typed_image ZE Z e typed np yr0).mpr hy))
    · intro T tq s sf U uq good
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q T).mp tq
      obtain ⟨s0,sf0,rfl⟩:=(e.full F s).mp sf
      obtain ⟨U0,uq0,rfl⟩:=(e.full Q U).mp uq
      obtain ⟨B,bq,bu,t,tf,step,yes⟩:=pref T0 tq0 s0 sf0 U0 uq0 ((eff_q_prefix_image Z ZE e typed np).mpr good)
      exact ⟨e.map B,e.mem.mpr bq,(entry B U0).mp bu,e.map t,e.mem.mpr tf,
        (eff_q_step_image Z ZE e hw space sf0 tf).mp step,(eff_q_prefix_image Z ZE e typed np).mp yes⟩
    · intro i iw U uq
      obtain ⟨i0,iw0,rfl⟩:=(e.full w i).mp iw
      obtain ⟨U0,uq0,rfl⟩:=(e.full Q U).mp uq
      obtain ⟨B,bq,bu,v,vw,vote⟩:=digit i0 iw0 U0 uq0
      have hy:EffDigitVote Z w R F NP B i0 v:=⟨iw0,vw,vote⟩
      exact ⟨e.map B,e.mem.mpr bq,(entry B U0).mp bu,e.map v,e.mem.mpr vw,
        ((eff_digit_vote_image ZE Z e typed np).mp hy).2.2⟩
  · rintro ⟨cone,pref,digit⟩
    refine ⟨?_,?_,?_⟩
    · intro c cr U uq
      obtain ⟨T,tq,tu,good⟩:=cone (e.map c) (e.mem.mpr cr) (e.map U) (e.mem.mpr uq)
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q T).mp tq
      exact ⟨T0,tq0,(entry T0 U).mpr tu,fun y yr hy=>(vp_rud_le_image ZE Z e).mpr
        (good (e.map y) (e.mem.mpr yr) ((eff_analytic_at_typed_image ZE Z e typed np yr).mp hy))⟩
    · intro T tq s sf U uq good
      obtain ⟨B,bq,bu,t,tf,step,yes⟩:=pref (e.map T) (e.mem.mpr tq) (e.map s) (e.mem.mpr sf)
        (e.map U) (e.mem.mpr uq) ((eff_q_prefix_image Z ZE e typed np).mp good)
      obtain ⟨B0,bq0,rfl⟩:=(e.full Q B).mp bq
      obtain ⟨t0,tf0,rfl⟩:=(e.full F t).mp tf
      exact ⟨B0,bq0,(entry B0 U).mpr bu,t0,tf0,(eff_q_step_image Z ZE e hw space sf tf0).mpr step,
        (eff_q_prefix_image Z ZE e typed np).mpr yes⟩
    · intro i iw U uq
      obtain ⟨B,bq,bu,v,vw,vote⟩:=digit (e.map i) (e.mem.mpr iw) (e.map U) (e.mem.mpr uq)
      obtain ⟨B0,bq0,rfl⟩:=(e.full Q B).mp bq
      obtain ⟨v0,vw0,rfl⟩:=(e.full w v).mp vw
      have hy:EffDigitVote ZE (e.map w) (e.map R) (e.map F) (e.map NP) (e.map B0) (e.map i) (e.map v0):=
        ⟨e.mem.mpr iw,e.mem.mpr vw0,vote⟩
      exact ⟨B0,bq0,(entry B0 U).mpr bu,v0,vw0,((eff_digit_vote_image ZE Z e typed np).mpr hy).2.2⟩

#print axioms eff_q_prefix_image
#print axioms eff_q_step_image
#print axioms eff_Q_dense_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
