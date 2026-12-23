import UltimateL_WoodinGHUnionGeneratingTheta
import UltimateL_WoodinGHReadyODConcentration

/-! A fine countably complete Martin measure for the top trace model. Only countable choice for reals is used here, as the seed can be a pointclass. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)
variable {D U : M.Domain} (pow : M.IsPowerSetOf D R)
    (law : GhMartin Z ω R N P o D U)

include real np pow law in
theorem gh_union_martin_complete (rcc : Rcc_d J ω R) : FilterZF.Cc_d (M := M) ω D U := by
  intro F ff
  obtainₛ W,un := ⟪ω ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ GhBaseReal(ω,R,N,P,o,c,A)⟫ using J
  have total i (iw : M.mem i ω) : ∃ c, M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,base⟩ := (law A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,base⟩⟩
  obtain ⟨f,gf,pick⟩ := rcc ω T (fun _ => id) total
  have fn := fn0_of_function_l K gf
  obtain ⟨a,ar,all⟩ := gh_pack_sequence Z (P := P) (o := o) real np fn
  obtain ⟨S,h⟩ := gh_hull_exists Z (ω := ω) N P o ar
  refine ⟨S,(pow S).mpr h.2.1.1,?_⟩
  intro i A iw ia
  obtain ⟨c,_,ic⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ib,base⟩ := (read i c).mp (pick i c ic)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ib
  exact base a S h (all S h.2.1 h.1 i c ic)

include real in
theorem gh_union_fine_martin (ad : AD_d J) (rcc : Rcc_d J ω R) :
    ∃ D U, GhFineCountable Z ω R D U := by
  obtain ⟨n,digits,_⟩ := gh_pairing_od Z real
  obtain ⟨p,run,_⟩ := gh_od_responses Z real
  obtain ⟨e,empty,ew⟩ := real.1.1.1
  obtainₛ D,pow := ⟪𝒫(R)⟫
  obtain ⟨U,law⟩ := gh_martin_exists Z ω R n p e D
  exact ⟨D,U,pow,gh_martin_maximal Z real digits empty ew run pow law ad,
    gh_union_martin_complete Z real digits pow law rcc,fun _ h => gh_martin_fine Z pow law h,
    gh_martin_countable Z real digits empty ew pow law⟩

#print axioms gh_union_martin_complete
#print axioms gh_union_fine_martin
end UltimateL.Intro.RankMarker
