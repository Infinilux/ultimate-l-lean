import UBEffectiveQLiteralSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

/-- Only the two literal fixed effective frame parameters in the
parameter-free constructible base are needed for every low reader. -/
set_predicate EffQLowBase / effQLowBase_m (z H h) in M using Z.1,K :=
  ⟪∃p B,pair_sat_l(p,z,z)∧tc_sat_l(p,B)∧la_sat_l(B,H)∧la_sat_l(B,h)⟫

noncomputable def effQLowBaseFormula:Formula 1 3:=
  effQLowBase_m (.bound 0) (.bound 1) (.bound 2)

theorem effQLowBaseFormula_closed:effQLowBaseFormula.FreeClosed:=by
  apply effQLowBase_m_freeClosed <;> rfl

include Z in
theorem eff_Q_low_base_source
    {w R z H h F idx L A NP D b C U P O Q V k:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (zw:M.mem z w):EffQLowBase z H h:=by
  obtain ⟨c,cf,cr⟩:=fn0_constant_l K (A:=w) zw
  have cR:M.mem c R:=(src.real.2 c).mpr (fn0_function_l K cf)
  obtain ⟨S,seedc⟩:=seed_exists Z z c
  obtain ⟨B,seed⟩:=seed_exists Z z z
  let V':=relativeModel Z B
  let ZV':=la_model_zf_l B Z seed.transitive
  let k':=ZF.modelsKP ZV'
  let j:=la_inner_l Z seed.transitive
  let w':V'.Domain:=⟨w,la_ordinal_l B (ZF.models_kpi_l Z) seed.transitive (src.real.1.isOrdinal K)⟩
  let z':V'.Domain:=⟨z,seed.contains_left Z⟩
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
  have cl:La_d B c:=eq ▸ c'.property
  obtain ⟨hH,hh,_⟩:=src.low c S cR seedc
  have hB:=seed_mono_both Z seedc (seed.contains_left Z) cl seed.transitive hH
  have hB':=seed_mono_both Z seedc (seed.contains_left Z) cl seed.transitive hh
  obtain ⟨p,pp,tc⟩:=seed
  exact ⟨p,B,pp,tc,hB,hB'⟩

include Z in
theorem eff_Q_low_from_base {z H h:M.Domain}(base:EffQLowBase z H h)
    {u U:M.Domain}(seed:Seed (M:=M) z u U):
    La_d U H∧La_d U h:=by
  obtain ⟨p,B,pp,tc,bh,bf⟩:=base
  have bs:Seed (M:=M) z z B:=⟨p,pp,tc⟩
  exact ⟨seed_mono_both Z bs (seed.contains_left Z) (seed.contains_left Z) seed.transitive bh,
    seed_mono_both Z bs (seed.contains_left Z) (seed.contains_left Z) seed.transitive bf⟩

include Z ZE in
theorem eff_Q_low_base_image (e:FullMap M E){z H h:M.Domain}(b:EffQLowBase z H h):
    EffQLowBase (e.map z) (e.map H) (e.map h):=by
  obtain ⟨p,B,pp,tc,bh,bf⟩:=b
  have seed:=vp_seed_image ZE Z e (show Seed (M:=M) z z B from ⟨p,pp,tc⟩)
  obtain ⟨q,qq,tt⟩:=seed
  have la a (h:La_d B a):La_d (e.map B) (e.map a):=by
    obtain ⟨α,V,⟨o,v⟩,ha⟩:=h
    exact ⟨e.map α,e.map V,⟨(KP.kp_ord_image_l K (ZF.modelsKP ZE) e.map e.inj e.full).mp o,
      ja_value_image_l e.map e.inj e.full v⟩,e.mem.mpr ha⟩
  exact ⟨q,e.map B,qq,tt,la H bh,la h bf⟩

#print axioms effQLowBaseFormula_closed
#print axioms eff_Q_low_base_source
#print axioms eff_Q_low_from_base
#print axioms eff_Q_low_base_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
