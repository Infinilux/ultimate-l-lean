import UBDerivedStemHODLocal
import ColumnVpHartogsRank
import UBFixedHCDirectedBarrier
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
/-- The true ambient-parameter HOD Hartogs of the literal local
realspace is STRICTLY above the first local L(S,d) Hartogs. This
uses the same actual relative factor inside HOD_{S,x}; no comparison
between unrelated ordinal cutoffs is assumed. -/
theorem vp_local_hod_clock_above_first {w R S x d q D B G a : M.Domain}
    (real:Baire_d J w R) (sord:∀u,M.mem u S→M.IsOrdinal u)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (graph:VpFirstGraph Z S D B G) (da:Rd_entry_d d a G)
    {v C θ:(hb_model_l Z q).Domain} (_vw:v.val=w)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v C)
    (th:(hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ C) :
    M.mem a θ.val := by
  let H := hb_model_l Z q
  let ZH := hb_model_zf_l Z q
  let CH := hb_model_zfc_l Z q
  let JH := kp_pair_l (ZF.modelsKP ZH)
  obtain ⟨T,seed⟩ := seed_exists Z S x
  obtain ⟨U,factor⟩ := seed_exists Z S d
  let L := relativeModel Z U
  let ZL := la_model_zf_l U Z factor.transitive
  let JL := kp_pair_l (ZF.modelsKP ZL)
  have all b (bl:La_d U b) : Hb_d q b :=
    relative_factor_all_hb Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair b
      ((relative_degree_factor Z real xr seed deg factor b).mpr bl)
  let k : FullMap L H := ⟨fun u=>⟨u.val,all u.val u.property⟩,
    fun _ _ eq=>Subtype.ext (congrArg (fun x : H.Domain=>x.val) eq),
    fun a y=>⟨fun h=>⟨⟨y.val,la_transitive_l U (ZF.models_kpi_l Z) factor.transitive a.property h⟩,h,Subtype.ext rfl⟩,
      fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨h,heq,_,w₀,hw₀,hh⟩ := graph.2 d a da U factor
  obtain ⟨κ,_,κθ,_,dle,_,_,_,_⟩ := vp_hartogs_rank_parameters CH br th
  have hv : k.map w₀=v := br.1.eq_l ZH.1
    (image_omega_kp_l k.map k.inj k.full ZL (ZF.modelsKP ZH) hw₀) |>.symm
  have oh := (KP.kp_ord_image_l (ZF.modelsKP ZL) (ZF.modelsKP ZH) k.map k.inj k.full).mp hh.1
  have no (κh:H.mem κ (k.map h)) : False := by
    obtain ⟨κ₀,κ₀h,eq⟩ := (k.full h κ).mp κh
    obtain ⟨f,fi⟩ := (hh.2 κ₀ (hh.1.mem κ₀h)).mp κ₀h
    have fi' : H.IsSetInjectionFromTo JH (k.map f) κ v :=
      eq ▸ hv ▸ image_injection_l (hEN:=ZH.1) (hPN:=KP.exists_pair (ZF.modelsKP ZH)) k.map k.inj k.full fi
    obtain ⟨g,gi⟩ := dle
    exact vp_baire_not_counted ZH br (ZF.exists_compositionInjection ZH JH gi fi')
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZH) oh th.1 with eq|lt|gt
  · exact (no (eq.symm ▸ κθ)).elim
  · exact heq ▸ lt
  · exact (no (oh.transitive θ gt κ κθ)).elim

#print axioms vp_local_hod_clock_above_first
end UltimateL.HODSeat.RelativeDegree.Vopenka
