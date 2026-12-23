import YesMetaZFC.Model.SetTheory.Embedding.Elementary
import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Internal.Countable
import UltimateL_WoodinGHHullCount

/-! Use DC only on the countable set of formula, variable and parameter-list
queries arising at the current stage. No global Skolem function on X is chosen. -/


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

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

theorem gh_hull_answer (ux : M.mem u X) (a i s w c : M.Domain)
    (tag : KPair_d M t a i) (pack : KPair_d M p t s) :
    ∃ x, M.mem x X ∧ Ssk_choice_d J w c X u p x := by
  by_cases ex : ∃ y, M.mem y X ∧ Ssk_wit_d J w c X u a i s y
  · obtain ⟨y,yx,h⟩ := ex
    exact ⟨y,yx,a,i,t,s,tag,pack,.inl h⟩
  exact ⟨u,ux,a,i,t,s,tag,pack,.inr ⟨ex,rfl⟩⟩

include hw dc in
set_option maxHeartbeats 2000000 in
theorem gh_hull_responses (ux : M.mem u X) (small : M.CardinalLessOrEqual J D w)
    (total : ∀ p, M.mem p D → ∃ x, M.mem x X ∧ Ssk_choice_d J w c X u p x) :
    ∃ N, M.MemberSubset N X ∧ M.CardinalLessOrEqual J N w ∧
      ∀ p, M.mem p D → ∃ x, M.mem x N ∧ Ssk_choice_d J w c X u p x := by
  obtain ⟨L,lf,inj⟩ := small
  obtainₛ W,un := ⟪w ∪ X⟫
  obtainₛ G,_rel,read := ⟪i,x ∈ W | ∀ p ∈ D, rd_entry0_sat_l(p,i,L) →
    Ssk_choice_d(w,c,X,u,p,x)⟫ using J
  have hits i (iw : M.mem i w) : ∃ x, M.mem x X ∧ Rd_entry_d i x G := by
    by_cases ex : ∃ p, M.mem p D ∧ Rd_entry_d p i L
    · obtain ⟨p,pd,pi⟩ := ex
      obtain ⟨x,xx,ans⟩ := total p pd
      refine ⟨x,xx,(read i x).mpr ⟨(un i).mpr (.inl iw),(un x).mpr (.inr xx),?_⟩⟩
      intro q _ qi
      exact inj p q i pi qi ▸ ans
    exact ⟨u,ux,(read i u).mpr ⟨(un i).mpr (.inl iw),(un u).mpr (.inr ux),
      fun p pd pi => (ex ⟨p,pd,pi⟩).elim⟩⟩
  obtain ⟨F,ff,law⟩ := dc_uniformize_l Z hw dc hits
  have fn := fn0_function_l K ff
  obtainₛ N,ran := ⟪ranₛ(F)⟫ via fn
  refine ⟨N,?_,gh_hull_range Z hw ff ran,?_⟩
  · intro x xn
    obtain ⟨_,ix⟩ := (ran x).mp xn
    exact (ff.bound_l ix).2
  intro p pd
  obtain ⟨i,iw,pi⟩ := lf.2.2 p pd
  obtain ⟨x,_,ix⟩ := ff.2.1 i iw
  exact ⟨x,(ran x).mpr ⟨i,ix⟩,((read i x).mp (law i x ix)).2.2 p pd pi⟩

theorem gh_hull_response_read (tag : KPair_d M t a i) (pack : KPair_d M p t s)
    (ans : Ssk_choice_d J w c X u p x) (ex : ∃ y, M.mem y X ∧ Ssk_wit_d J w c X u a i s y) :
    Ssk_wit_d J w c X u a i s x := by
  obtain ⟨b,j,v,r,tag',pack',hit⟩ := ans
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pack pack'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact hit.resolve_right (fun h => h.1 ex)

#print axioms gh_hull_answer
#print axioms gh_hull_responses
#print axioms gh_hull_response_read
end UltimateL.Intro.RankMarker
