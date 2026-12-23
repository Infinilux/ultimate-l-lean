import UltimateL_WoodinGHKunenImage
import UltimateL_WoodinGHRankLabels

/-! An ordinal name for an ultrafilter below Θ. The name
depends on a selector, but the measure it reads does not
depend on the representative of the ordinal quotient. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R D U κ V B F X f θ : M.Domain}
    (real : Baire_d J ω R) (fine : GhFineCountable Z ω R D U)
    (ord : M.IsOrdinal κ) (ultra : Maximal_d (ℳ := M) κ V)
    (cc : FilterZF.Cc_d ω κ V) (pow : M.IsPowerSetOf B κ)
    (chart : M.IsSetFunctionFromTo J F R B) (onto : M.IsSetSurjectiveOnto J F R B)

set_predicate GhKunenName / ghKunenName_m (D κ U a V) in M using Z, Z.1 :=
  ⟪∃ G δ q f, rq_ordinal_spec_sat_l(D,κ,U,G,δ,q) ∧ rd_entry0_sat_l(f,a,q) ∧
    Ed_push_d(D,κ,U,f,V)⟫

include fine in
theorem gh_kunen_sub {a W : M.Domain} (h : GhKunenName (M := M) D κ U a V)
    (k : GhKunenName (M := M) D κ U a W) : M.MemberSubset V W := by
  obtain ⟨G,δ,q,g,s,ga,left⟩ := h
  obtain ⟨H,γ,r,t,p,ta,right⟩ := k
  have l := (rq_ordinal_spec_l Z).mp s
  obtain ⟨rfl,rfl,rfl⟩ := gh_quotient_unique Z l ((rq_ordinal_spec_l Z).mp p)
  obtain ⟨E,eu,eq⟩ := (l.read g t a a ga ta).1.mp rfl
  have fg := (l.space g).mp (l.function.input_mem_of_pairMember ga)
  intro A av
  obtain ⟨ak,Y,yu,pull⟩ := (left A).mp av
  obtain ⟨T,tu,te,ty⟩ := fine.2.1.1.2.2.2 E Y eu yu
  obtain ⟨L,read⟩ := ed_pull_l Z D t A
  refine (right A).mpr ⟨ak,L,fine.2.1.1.2.2.1 T L tu ?_ (fun x h => ((read x).mp h).1),read⟩
  intro x xt
  obtain ⟨xd,i,ia,xi⟩ := (pull x).mp (ty x xt)
  obtain ⟨j,_,xj,xj'⟩ := eq x (te x xt)
  obtain rfl := fg.1.2 x i j xi xj
  exact (read x).mpr ⟨xd,i,ia,xj'⟩

include fine in
theorem gh_kunen_name_od {a} (hw : M.IsOmega ω) (do' : Od_d D) (uo : Od_d U)
    (ok : M.IsOrdinal κ) (oa : M.IsOrdinal a) (h : GhKunenName (M := M) D κ U a V) :
    Od_d V := by
  let φ : UnarySchema 4 := ⟨closedₛ ghKunenName_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [D,κ,U,a].get i,fun _ => D⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases do' (Fin.cases (hod_od_l (hod_ordinal_l Z ok))
    (Fin.cases uo (Fin.cases (hod_od_l (hod_ordinal_l Z oa)) (fun i => i.elim0)))))
  intro W
  have read : φ.denote ρ W ↔ GhKunenName (M := M) D κ U a W := by
    simp only [φ,schema_eval,ghKunenName_sat_l Z]
    rfl
  exact read.trans ⟨fun r => Z.1.eq_of_same_members W V fun p =>
    ⟨gh_kunen_sub Z fine r h p,gh_kunen_sub Z fine h r p⟩,fun eq => eq.symm ▸ h⟩

include real ultra cc in
theorem gh_kunen_od (ad : AD_d J) (dc : Dc_d J ω) (th : Theta J R θ)
    (kt : M.mem κ θ) : Od_d V := by
  obtain ⟨Y,W,yo,wo,mu⟩ := gh_martin_od Z real ad dc
  obtain ⟨g,fg,push⟩ := gh_kunen_below Z real mu ultra cc ad th kt
  have ok := th.1.mem kt
  obtain ⟨G,δ,q,chart'⟩ := rq_ordinal_quotient_l Z real.1 dc ok
    (ultra.2.1 κ ultra.1.2.1) mu.2.1 mu.2.2.1
  obtain ⟨a,ad',ga⟩ := chart'.function.2.2 g ((chart'.space g).mpr (fn0_function_l K fg))
  exact gh_kunen_name_od Z mu real.1 yo wo ok (chart'.ordinal.mem ad')
    ⟨G,δ,q,g,(rq_ordinal_spec_l Z).mpr chart',ga,push⟩

#print axioms gh_kunen_sub
#print axioms gh_kunen_name_od
#print axioms gh_kunen_od
end UltimateL.Intro.RankMarker
