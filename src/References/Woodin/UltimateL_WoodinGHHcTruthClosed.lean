import UltimateL_WoodinGHHcTruthModel

/-! HC is closed under every rudimentary operation. Transfer the
single totality sentence to a countable elementary collapse fixing the
three arguments, then use uniqueness of the value. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
local_alias "P₀" => ZF.models_kpi_l Z
variable {S κ B T a b w D H R t i j k u y A c : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (real : Baire_d J w R)
variable (hc : ∀ y, M.mem y H ↔ Kh_counted_d w y)

include Z hw in
theorem gh_hc_hull_rud (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (emb : GhHullMap Z w T A B j) (ua : M.mem u A) (ut : M.mem u T) :
    Rd_closed_d B := by
  have ub := emb.2.2.1 u ua
  let nb : Nonempty {y // M.mem y B} := ⟨⟨u,ub⟩⟩
  let nt : Nonempty {y // M.mem y T} := ⟨⟨u,ut⟩⟩
  let η : Env (rt_model_l B nb) 2 := ⟨fun _ => ⟨u,ub⟩,fun _ => ⟨u,ub⟩⟩
  let ρ : Env (rt_model_l T nt) 2 := ⟨fun _ => ⟨u,ut⟩,fun _ => ⟨u,ut⟩⟩
  have law := gh_hull_agree Z hw emb nb nt ghMoveRud gh_move_rud_closed η ρ
    (fun _ => emb.2.2.2.1 u ua)
  exact (gh_move_rud_read Z emb.1 nb η).mp (law.mpr ((gh_move_rud_read Z tt nt ρ).mpr rt))

include real dc hc in
set_option maxHeartbeats 1700000 in
theorem gh_hc_space_closed : Rd_closed_d H := by
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨S,seed⟩ := seed_exists Z R R
  obtain ⟨T,lev⟩ := ja_value_exists_l S P₀ κ
  have jt : Ja_d (M:=M) S κ T := ⟨hart.1,lev⟩
  have tt := ja_transitive_l S P₀ seed.transitive lev
  have rt := plain_jensen_limit_rud Z reg.isLimitOrdinal jt
  intro k a b c ah bh ch t val
  obtain ⟨D,dh,inside⟩ := gh_hc_family Z real.1 (fun i : Fin 3 => [a,b,c].get i)
    (Fin.cases ((hc a).mp ah) (Fin.cases ((hc b).mp bh) (Fin.cases ((hc c).mp ch) (fun i => i.elim0))))
  obtain ⟨A,ta,sa,da,_⟩ := gh_hull_support Z real.1 dh dh
  have at' := gh_hc_cut Z real wk reg seed jt
    (gh_counted_subset Z real.1 ta sa (show M.MemberSubset A A from fun _ => id))
  have sub := tt A at'
  obtain ⟨B,j,emb⟩ := gh_hull_collapse Z real.1 dc tt ta ⟨D,da⟩ sub sa
  have rb := gh_hc_hull_rud Z real.1 tt rt emb da (sub D da)
  have db := emb.2.2.1 D da
  have tb := rb k a b c (emb.1 D db a (inside 0)) (emb.1 D db b (inside 1))
    (emb.1 D db c (inside 2)) t val
  exact (hc t).mpr (gh_counted_subset Z real.1 emb.1 emb.2.1 (emb.1 t tb))

#print axioms gh_hc_hull_rud
#print axioms gh_hc_space_closed
end UltimateL.Intro.RankMarker
