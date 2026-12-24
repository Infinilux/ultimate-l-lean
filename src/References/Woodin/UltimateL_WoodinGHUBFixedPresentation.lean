import UltimateL_WoodinGHUBMSRKTree
import UltimateL_WoodinGHUBMSBuild
import UltimateL_WoodinOrdinaryMeasures

/-! Every universally Baire set admits a particular ordinal tree
whose height and nodes are fixed by every presentation of the indicated
countable stationary tower. The weak homogeneity system is extracted
from the given set at a strictly higher completeness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

open UltimateL.Intro.WeakCollapse.OrdinaryMeasures

set_option maxHeartbeats 3200000 in
theorem gh_ub_fixed_presentation (pc : Wd_proper_d I) {w R B δ V : M.Domain}
    (real : Baire_d I w R) (sub : M.MemberSubset B R) (ub : UniversalBaire (M:=M) w R B)
    (wd : Woodin_d I δ) (rank : V_d I δ V) : GhUBFixedPresentation C w V B := by
  have hw := real.1
  have od := v_ordinal_l I rank
  have wδ : M.mem w δ := by
    obtain ⟨u,_,hu,ud,_⟩ := wd
    exact hu.eq_l Z.1 hw ▸ ud
  obtain ⟨D,power⟩ := ZF.exists_powerSet Z w
  obtain ⟨τ,card,eq⟩ := ZFC.cardinal_rep_l I C D
  obtain ⟨g,gb⟩ := eq.symm Z I
  have size : M.CardinalLessOrEqual I D τ := ⟨g,gb.1⟩
  obtain ⟨η,τη,dη,wη,_⟩ := gh_ub_ms_fixed_heights_unbounded C hw wd rank pc card.1
  have oη : M.IsOrdinal η := by
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wη
    exact reg.isCardinal.1
  have wη' := oη.transitive _ dη _ wδ
  obtain ⟨P,Q,_,_,T,U,_,_,_,_,small,rows,laws⟩ :=
    absorbed_pair C pc real ((theorem32_exact C real sub).mp ub) oη wη'
  have pool : Rq_complete_pool_d w P η U := by
    intro μ hm
    obtain ⟨n,X,nw,words,maximal,complete⟩ := rows μ hm
    exact ⟨n,X,nw,(rq_words_l Z).mpr words,maximal,complete⟩
  obtain ⟨L,idx,θ,Codes,J,Λ,Y,H,S,_,ix,dθ,_,dΛ,woodθ,woodΛ,_,chart,sh,nodes,proj⟩ :=
    gh_ub_ms_build_complement C (Q:=Q) (T:=T) hw pc od small power size oη τη wη' pool
  refine ⟨Λ,Y,H,S,sh,?_,?_⟩
  · intro x
    constructor
    · intro xb
      have fx := fn0_of_function_l K ((real.2 x).mp (sub _ xb))
      exact (proj x fx).mpr fun measured => ((laws x fx).2.2.2.mpr measured) xb
    intro xs
    have fx := fn0_of_function_l K (xs.elim fun _ h => h.2.2.1)
    exact Classical.byContradiction fun no => (proj x fx).mp xs ((laws x fx).2.2.2.mp no)
  intro P₀ U₀ G order gen car a
  have height := gh_ub_ms_fixed_height_of_woodin C order gen hw wd rank car a dθ woodθ
  have alphabet := gh_ub_ms_fixed_height_of_woodin C order gen hw wd rank car a dΛ woodΛ
  exact ⟨alphabet,gh_ub_ms_rk_tree C order gen hw wd rank car a pool dη chart ⟨δ,dθ⟩ height alphabet sh nodes ix⟩

theorem gh_ub_fixed_source : GhUBFixedSource := by
  intro M C _ pc w R B δ V real sub ub wd rank
  exact gh_ub_fixed_presentation C pc real sub ub wd rank

#print axioms absorbed_pair
#print axioms gh_ub_fixed_presentation
#print axioms gh_ub_fixed_source
end UltimateL.Intro.RankMarker
