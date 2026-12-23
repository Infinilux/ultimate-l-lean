import UltimateL_WoodinGHHcTruthClosed
import UltimateL_WoodinGHCutDerivation
import UltimateL_WoodinGHThinCount

/-! Native ordinal pairing over HC is total on its ordinals. Reflect the
pairing assertion with its inputs literally fixed; the ambient unique pair
automatically has all its witnesses in HC. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {w R H a b : M.Domain}

set_option maxHeartbeats 5000000 in
theorem gh_hc_ordinal_pair (real : Baire_d J w R) (dc : Dc_d J w)
    (space : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ah : Kh_counted_d w a) (bh : Kh_counted_d w b) :
    ∃ c, M.IsOrdinal c ∧ Kh_counted_d w c ∧ GhPairCert J H a b c := by
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨S,seed⟩ := seed_exists Z R R
  obtain ⟨T,lev⟩ := ja_value_exists_l S P₀ κ
  have jt : Ja_d (M:=M) S κ T := ⟨hart.1,lev⟩
  have tt := ja_transitive_l S P₀ seed.transitive lev
  have rt := plain_jensen_limit_rud Z reg.isLimitOrdinal jt
  have ak := (hart.2 a oa).mpr (gh_thin_small Z real.1 ah)
  have bk := (hart.2 b ob).mpr (gh_thin_small Z real.1 bh)
  obtain ⟨c,_,_,at',bt,ct,t,ti,p,pi,X,xi,rel,ri,D,di,F,fi,pair,ot,order,px,pred,collapse,range⟩ :=
    gh_cut_pair_exists Z real.1 wk reg seed.transitive jt ak bk
  have cert : GhPairCert J T a b c :=
    ⟨at',bt,ct,t,ti,p,pi,X,xi,rel,ri,D,di,F,fi,pair,ot,order,px,pred,collapse,range⟩
  obtain ⟨A,ta,sa,aA,bA⟩ := gh_hull_support Z real.1 ah bh
  have AT := gh_hc_cut Z real wk reg seed jt
    (gh_counted_subset Z real.1 ta sa (show M.MemberSubset A A from fun _ => id))
  obtain ⟨B,j,map⟩ := gh_hull_collapse Z real.1 dc tt ta ⟨a,aA⟩ (tt A AT) sa
  have rb := gh_hc_hull_rud Z real.1 tt rt map aA at'
  let nT : Nonempty {z // M.mem z T} := ⟨⟨a,at'⟩⟩
  let nB : Nonempty {z // M.mem z B} := ⟨⟨a,map.2.2.1 a aA⟩⟩
  let η : Env (rt_model_l B nB) 2 :=
    ⟨Fin.cases ⟨a,map.2.2.1 a aA⟩ (fun _ => ⟨b,map.2.2.1 b bA⟩),fun _ => ⟨a,map.2.2.1 a aA⟩⟩
  let ρ : Env (rt_model_l T nT) 2 :=
    ⟨Fin.cases ⟨a,at'⟩ (fun _ => ⟨b,bt⟩),fun _ => ⟨a,at'⟩⟩
  let φ : Formula 1 2 := .existsE (oc_pair_m (𝒞:=kpair_convention_l) (.bound 1) (.bound 2) .newest)
  have cl : φ.FreeClosed := oc_pair_m_freeClosed _ _ _ rfl rfl rfl
  have eq := gh_hull_agree Z real.1 map nB nT φ cl η ρ
    (Fin.cases (map.2.2.2.1 a aA) (fun _ => map.2.2.2.1 b bA))
  have yes : Formula.satisfies ρ φ := by
    refine ⟨⟨c,ct⟩,?_⟩
    exact (oc_pair_sat_l (rt_pair_l tt nT Z.1 (gh_rud_pair Z rt)) (rt_model_ext_l Z.1 tt nT) _ _ _ _).mpr
      ((gh_pair_cert_read Z tt nT rt _ _ _).mpr cert)
  obtain ⟨v,val⟩ := eq.mpr yes
  have sm : GhPairCert J B a b v.val := (gh_pair_cert_read Z map.1 nB rb _ _ _).mp
    ((oc_pair_sat_l (rt_pair_l map.1 nB Z.1 (gh_rud_pair Z rb)) (rt_model_ext_l Z.1 map.1 nB) (η.push v) (.bound 1) (.bound 2) .newest).mp val)
  have sub : M.MemberSubset B H := fun z zb =>
    (space z).mpr (gh_counted_subset Z real.1 map.1 map.2.1 (map.1 z zb))
  exact ⟨v.val,(oc_pair_types_l J Z (gh_pair_cert_ambient Z sm)).2.2,
    (space _).mp (sub v.val v.property),gh_pair_cert_up Z sub sm⟩

#print axioms gh_hc_ordinal_pair
end UltimateL.Intro.RankMarker
