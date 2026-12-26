import UBEffectiveRun
import UBRelativePositiveGame
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

structure EffGameBase (w T F E L H:M.Domain):Prop where
  tr:M.TransitiveSet T
  rud:Rd_closed_d T
  wh:M.mem w T
  fh:M.mem F T
  eh:M.mem E T
  lh:M.mem L T
  rh:M.mem H T
  space:Fseq_space_d J w w F
  num:Gs_number_d J w F E
  clock:Turns Z w L H

include Z in
theorem eff_game_join {w R T F E L H x y:M.Domain}
    (real:Baire_d J w R)(b:EffGameBase Z w T F E L H)(xr:M.mem x R)(yr:M.mem y R):
    ∃ r,M.mem r R∧VpRudLe w T x r∧VpRudLe w T y r:=by
  obtain ⟨r,rf,rx,ry⟩:=b.clock.join ((real.2 x).mp xr) ((real.2 y).mp yr)
  exact ⟨r,(real.2 r).mpr rf,eff_reindex Z real.1 b.tr b.rud b.wh b.lh b.clock.left.1 rf ((real.2 x).mp xr) rx,
    eff_reindex Z real.1 b.tr b.rud b.wh b.rh b.clock.right.1 rf ((real.2 y).mp yr) ry⟩

include Z in
theorem eff_actual_run {w T F E L H x r σ:M.Domain}(base:EffGameBase Z w T F E L H)
    (rf:M.IsSetFunctionFromTo J r w w)(p:Bool)
    (follow:Gm_follows_d J p w σ r)(read:Re_d J (if p then H else L) r x):
    EffRun Z w F (if p then H else L) σ x r:=by
  intro i iw v iv
  obtain ⟨j,jw,edge⟩:=base.clock.cover i iw
  cases p with
  |true=>
    rcases edge with e|e
    · obtain ⟨s,sf,sr,_⟩:=ds_prefix_l J Z base.clock.hw rf iw
      exact .inr ⟨fun k _ ki=>base.clock.odd k i ki (base.clock.even j i e),
        s,(base.space s).mpr ⟨i,iw,sf⟩,sr,follow i iw (base.clock.even j i e) s sr v iv⟩
    · exact .inl ⟨j,jw,e,(read.2 j v).mpr ⟨i,e,iv⟩⟩
  |false=>
    rcases edge with e|e
    · exact .inl ⟨j,jw,e,(read.2 j v).mpr ⟨i,e,iv⟩⟩
    · obtain ⟨s,sf,sr,_⟩:=ds_prefix_l J Z base.clock.hw rf iw
      exact .inr ⟨fun k _ ki=>base.clock.odd j i e (base.clock.even k i ki),
        s,(base.space s).mpr ⟨i,iw,sf⟩,sr,follow i iw (base.clock.odd j i e) s sr v iv⟩

include Z in
theorem eff_game_reindex {w T F E L H r x:M.Domain}(b:EffGameBase Z w T F E L H)
    (rf:M.IsSetFunctionFromTo J r w w)(xf:M.IsSetFunctionFromTo J x w w)
    (p:Bool)(read:Re_d J (if p then H else L) r x):VpRudLe w T x r:=by
  cases p
  · exact eff_reindex Z b.clock.hw b.tr b.rud b.wh b.lh b.clock.left.1 rf xf read
  · exact eff_reindex Z b.clock.hw b.tr b.rud b.wh b.rh b.clock.right.1 rf xf read

include Z in
theorem eff_play_split {w R T F E L H σ c x:M.Domain}
    (real:Baire_d J w R)(base:EffGameBase Z w T F E L H)
    (cr:M.mem c R)(xr:M.mem x R)(dec:Gs_decode_d J w F E c σ)(above:VpRudLe w T c x)
    (p:Bool):
    ∃r,M.mem r R∧VpRudLe w T r x∧Gm_follows_d J p w σ r∧
      Re_d J (if p then H else L) r x:=by
  have xf:=(real.2 x).mp xr
  obtain ⟨z,zf,zl,zh⟩:=base.clock.join xf xf
  obtain ⟨r,rf,follow,opp⟩:=battle Z p real.1 base.space dec.1 zf
  have rr:=(real.2 r).mpr rf
  have read:Re_d J (if p then H else L) r x:=by
    cases p with
    |true=>
      exact restrict_by (Z:=Z) base.clock.right.1 rf xf (fun i n v en iv=>opp n
        (base.clock.right.1.output_mem_of_pairMember en) (base.clock.odd i n en) v ((zh.2 i v).mp iv |>.elim
          (fun j hj=>base.clock.right.1.1.2 i n j en hj.1 ▸ hj.2)))
    |false=>
      exact restrict_by (Z:=Z) base.clock.left.1 rf xf (fun i n v en iv=>opp n
        (base.clock.left.1.output_mem_of_pairMember en) (base.clock.even i n en) v ((zl.2 i v).mp iv |>.elim
          (fun j hj=>base.clock.left.1.1.2 i n j en hj.1 ▸ hj.2)))
  obtain ⟨S,C,ctx⟩:=eff_context_exists Z (y:=x) real.1 base.tr base.rud base.wh
  have sc:=eff_strategy_mem Z ctx base.fh base.eh base.num.function.1 ((real.2 c).mp cr) (ctx.mem Z above) dec
  have run:=eff_actual_run Z base rf p follow read
  have rc:M.mem r C:=by
    cases p
    · exact eff_run_mem Z ctx base.fh base.lh base.space base.clock.left xf (ctx.ymem Z) dec.1 sc rf run
    · exact eff_run_mem Z ctx base.fh base.rh base.space base.clock.right xf (ctx.ymem Z) dec.1 sc rf run
  exact ⟨r,rr,ctx.le Z rc,follow,read⟩

set_predicate EffPositive / eff_positive_m (w R T B) in M using Z.1 :=
  ⟪∀ c∈R,∃y∈R,y∈B∧VpRudLe(w,T,c,y)⟫
set_predicate EffResponse / eff_response_m (w R T B L H r) in M using J,Z.1 :=
  ⟪∃ x∈R,∃y∈R,y∈B∧re_sat_l(L,r,x)∧re_sat_l(H,r,y)∧VpRudLe(w,T,x,y)⟫

theorem eff_positive_response {w R T B F E L H:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(base:EffGameBase Z w T F E L H)
    (positive:EffPositive w R T B):
    ∃c σ,M.mem c R∧Gs_decode_d J w F E c σ∧
      ∀r,M.mem r R→Gm_follows_d J false w σ r→EffResponse Z w R T B L H r:=by
  obtainₛ A,law:=⟪r∈R | ¬EffResponse(w,R,T,B,L,H,r)⟫
  rcases (ad_iff_l J Z.1 real base.space).mp ad A (fun r ar=>((law r).mp ar).1) with
    ⟨σ,sf,win⟩|⟨σ,sf,win⟩
  · obtain ⟨c,cr,dec⟩:=gs_encode_l J Z real base.num.function sf
    obtain ⟨y,yr,yB,cy⟩:=positive c cr
    obtain ⟨r,rr,ry,fol,odd⟩:=eff_play_split Z real base cr yr dec cy true
    obtain ⟨x,xf,even⟩:=re_exists_l J Z base.clock.left.1 ((real.2 r).mp rr)
    exact (((law r).mp (win r rr fol)).2 ⟨x,(real.2 x).mpr xf,y,yr,yB,even,odd,
      vp_rud_le_trans Z real.1 (eff_game_reindex Z base ((real.2 r).mp rr) xf false even) ry⟩).elim
  · obtain ⟨c,cr,dec⟩:=gs_encode_l J Z real base.num.function sf
    exact ⟨c,σ,cr,dec,fun r rr fol=>Classical.byContradiction fun no=>
      win r rr fol ((law r).mpr ⟨rr,no⟩)⟩

#print axioms eff_game_join
#print axioms eff_actual_run
#print axioms eff_play_split
#print axioms eff_positive_response
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
