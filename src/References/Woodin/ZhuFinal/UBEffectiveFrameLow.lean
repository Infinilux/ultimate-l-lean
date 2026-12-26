import UBEffectiveFrameSource
import ColumnZhuEffectiveEnumRelative
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 3500000
include Z W in
theorem eff_rud_graph_image (e:FullMap N M) (op:Rd_sym) {a b c v:N.Domain}
    (h:Rd_fun_d op a b c v):Rd_fun_d op (e.map a) (e.map b) (e.map c) (e.map v):=by
  let ρ:Env N 4:=⟨fun i=>[a,b,c,v].get i,fun _=>a⟩
  let φ:=rd_graph_m op (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  exact (rd_graph_sat_l K (image_env_l e.map ρ) op _ _ _ _).mp
    ((delta0_image_l e.map e.inj e.full (rd_graph_delta_l op ..) ρ).mp
      ((rd_graph_sat_l k ρ op (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h))

include Z W in
theorem eff_rud_closed_image (e:FullMap N M) {H:N.Domain}(h:Rd_closed_d H):Rd_closed_d (e.map H):=by
  intro op a b c aH bH cH v val
  obtain ⟨a0,ah,rfl⟩:=(e.full H a).mp aH
  obtain ⟨b0,bh,rfl⟩:=(e.full H b).mp bH
  obtain ⟨c0,ch,rfl⟩:=(e.full H c).mp cH
  obtain ⟨u,hu⟩:=rd_fun_exists_l k op a0 b0 c0
  exact (rd_fun_unique_l Z.1 (eff_rud_graph_image Z W e op hu) val) ▸ e.mem.mpr (h op a0 b0 c0 ah bh ch u hu)

include Z W in
theorem eff_game_frame_image (e:FullMap N M) {w H F E L R:N.Domain}(base:EffGameBase W w H F E L R):
    EffGameBase Z (e.map w) (e.map H) (e.map F) (e.map E) (e.map L) (e.map R):=by
  exact ⟨image_transitive_l e.map e.full base.tr,eff_rud_closed_image Z W e base.rud,
    e.mem.mpr base.wh,e.mem.mpr base.fh,e.mem.mpr base.eh,e.mem.mpr base.lh,e.mem.mpr base.rh,
    image_fseq_l W Z e.map e.inj e.full base.clock.hw
      (image_omega_kp_l e.map e.inj e.full W K base.clock.hw) base.space,
    Gs_number_d.image_l W Z e.map e.inj e.full base.clock.hw base.num,
    UltimateL.HODSeat.RelativeDegree.turns_image Z W e base.clock⟩

include Z in
theorem eff_fixed_frame_low {w R z:M.Domain}(real:Baire_d J w R)
    (ze:∀a,¬M.mem a z)(zw:M.mem z w):
    ∃H h F E L P N,EffGameBase Z w H F E L P∧M.mem N H∧Npair_d J w N∧
      M.CardinalLessOrEqual J H w∧M.IsSetFunctionFromTo J h w H∧M.IsSetSurjectiveOnto J h w H∧
      ∀y U,M.mem y R→Seed (M:=M) z y U→
        La_d U H∧La_d U h∧La_d U F∧La_d U E∧La_d U L∧La_d U P∧La_d U N:=by
  obtain ⟨c,cf,cr⟩:=fn0_constant_l K (A:=w) zw
  obtain ⟨S,s⟩:=seed_exists Z z c
  let V:=relativeModel Z S
  let ZV:=la_model_zf_l S Z s.transitive
  let I0:=kp_pair_l (ZF.modelsKP ZV)
  let im:=la_inner_l Z s.transitive
  let e:FullMap V M:=⟨Subtype.val,im.inj,im.full⟩
  let w0:V.Domain:=⟨w,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive (real.1.isOrdinal K)⟩
  have hw0:=la_omega_l S Z s.transitive real.1
  have AC:=ordinal_real_relative_zfc Z real.1 (fun a ha=>(ze a ha).elim) cf s
  obtain ⟨S0,H0,F0,E0,L0,P0,N0,_,_,hc,base,nh,np⟩:=eff_actual_counted_frame ZV AC hw0
  obtain ⟨h,hf,ho⟩:=countable_surjection_zf_l ZV hc ⟨w0,base.wh⟩
  obtain ⟨g,gi⟩:=hc
  refine ⟨H0.val,h.val,F0.val,E0.val,L0.val,P0.val,N0.val,eff_game_frame_image Z ZV e base,e.mem.mpr nh,
    vp_npair_image Z ZV e np,⟨e.map g,image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gi⟩,
    KP.kp_function_from_to_image_l (ZF.modelsKP ZV) K e.map e.inj e.full hf,Wadge.move_onto ZV Z e.inj e.full ho,?_⟩
  intro y U yr sy
  let V':=relativeModel Z U
  let ZV':=la_model_zf_l U Z sy.transitive
  let k':=ZF.modelsKP ZV'
  let j:=la_inner_l Z sy.transitive
  let w':V'.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) sy.transitive (real.1.isOrdinal K)⟩
  let z':V'.Domain:=⟨z,sy.contains_left Z⟩
  have zw':V'.mem z' w':=zw
  obtain ⟨c',cf',cr'⟩:=fn0_constant_l k' (A:=w') zw'
  have cfM:=KP.kp_function_from_to_image_l k' K Subtype.val j.inj j.full (fn0_function_l k' cf')
  have eq:c'.val=c:=by
    apply cfM.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K cf).1.1
    intro i b
    constructor
    · intro ib
      obtain ⟨i0,b0,ab,ie,be⟩:=image_entry_pull_l k' Z.1 Subtype.val j.inj j.full ib
      have r:V'.mem i0 w'∧b0=z':=(cr' i0 b0).mp ab
      exact (cr i b).mpr ⟨ie ▸ r.1,be ▸ congrArg Subtype.val r.2⟩
    · intro ib
      obtain ⟨iw,rfl⟩:=(cr i b).mp ib
      obtain ⟨i0,iw0,rfl⟩:=j.full w' i |>.mp iw
      exact (image_entry_iff_l Subtype.val j.inj j.full (KP.exists_pair k') Z.1 i0 z' c').mp
        ((cr' i0 z').mpr ⟨iw0,rfl⟩)
  have cl:La_d U c:=eq ▸ c'.property
  have lift a(h:La_d S a):La_d U a:=seed_mono_both Z s (sy.contains_left Z) cl sy.transitive h
  exact ⟨lift _ H0.property,lift _ h.property,lift _ F0.property,lift _ E0.property,lift _ L0.property,
    lift _ P0.property,lift _ N0.property⟩

#print axioms eff_game_frame_image
#print axioms eff_fixed_frame_low
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
