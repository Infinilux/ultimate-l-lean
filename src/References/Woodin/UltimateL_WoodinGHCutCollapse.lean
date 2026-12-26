import UltimateL_WoodinGHCutExact

/-! An externally available collapse of ordinal range below the cut already
lies in the regular Jensen layer when its relation and domain do. No well-order
or chosen enumeration of the whole Jensen seed is used. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

variable {D R H : M.Domain}

include hw wk reg tr ju in
set_option maxHeartbeats 1450000 in
theorem gh_cut_collapse (du : M.mem D U) (ru : M.mem R U)
    (ak : M.mem a κ) (collapse : M.IsWellOrderCollapseFunction J H R X D)
    (range : M.IsRangeOf J a H) : M.mem H U := by
  have rd := plain_jensen_limit_rud Z reg.isLimitOrdinal ju
  have au := ja_ordinal_subset_l P₀ tr reg.isCardinal.1 ju.2 a ak
  obtain ⟨T,pack⟩ := J.total D R
  have tu := rd .opair D R D du ru du T (rd_opair_value_l Z.1 pack)
  have spread := gh_cut_spreads Z hw wk reg tr ghCutScanOp
    (fun tc rc bc tb _ xb fb => gh_cut_scan_cert Z tc rc bc tb xb fb)
  obtain ⟨F,B,fu,bu,fn,steps⟩ := gh_cut_steps Z hw wk reg tr ju ghCutScanOp
    (gh_cut_scan_unique Z) spread tu ak
  have law := gh_cut_scan_exact Z collapse range (reg.isCardinal.1.mem ak) pack fn steps
  obtain ⟨P,pu,prod⟩ := gh_club_product Z rd du au
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ ghCutFiber_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ gh_cut_fiber_delta .. }
  let ρ : Env M 4 := ⟨fun i => [D,a,B,F].get i,fun _ => F⟩
  obtain ⟨G,gu,cut⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal tr ju pu ψ ρ
    (Fin.cases du (Fin.cases au (Fin.cases bu (Fin.cases fu (fun i => i.elim0)))))
  have eq : G = H := by
    apply Z.1.eq_of_same_members
    intro p
    rw [cut,gh_cut_fiber Z collapse range fn law prod]
    simp only [ψ,schema_eval,ghCutFiber_sat_l Z.1]
    rfl
  exact eq ▸ gu

#print axioms gh_cut_collapse
end UltimateL.Intro.RankMarker
