import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import UltimateL_WoodinGHHullChain
import UltimateL_WoodinGHNameSupport

/-! A countable transitive collapse and an elementary embedding fixing the
prescribed transitive support pointwise. No well-order on X is used. -/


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

set_option maxHeartbeats 1600000 in
set_predicate GhHullMap / ghHullMap_m (w X A B j) in M using J :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∧
    A ⊆ B ∧ (∀ a ∈ A, rd_entry0_sat_l(a,a,j)) ∧
    ∃ d S c R, Smem_d(d,B,S) ∧ Smem_d(c,X,R) ∧ smap_sat_l(w,d,c,B,X,j)⟫

include hw dc in
set_option maxHeartbeats 2100000 in
theorem gh_hull_collapse (tx : M.TransitiveSet X) (ta : M.TransitiveSet A)
    (ne : ∃ u, M.mem u A) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w) :
    ∃ B j, GhHullMap Z w X A B j := by
  obtain ⟨u,ua⟩ := ne
  obtain ⟨c,R,model,read⟩ := smdl_membership_l J Z ⟨u,ax u ua⟩
  obtain ⟨N,d,S,sub,an,ns,elem⟩ := gh_countable_elementary Z hw dc model ⟨u,ua⟩ ax small
  obtain ⟨B,F,j,e,T,tb,iso,bij,inv,mem,emb⟩ :=
    selem_collapse_l Z hw tx ⟨model,read⟩ sub elem
  have fixes (a) (h : M.mem a A) : M.mem a B ∧ Rd_entry_d a a j := by
    obtain ⟨y,yb,ay⟩ := iso.function.2.1 a (an a h)
    obtain rfl := mc_fixed_transitive_l P₀ ta an h (iso.toMc_map_d.canonical_l P₀ tb ay)
    exact ⟨yb,(inv a a).mpr ay⟩
  obtain ⟨f,inj⟩ := ns
  exact ⟨B,j,tb,ZF.exists_compositionInjection Z J bij.1 inj,
    fun a h => (fixes a h).1,fun a h => (fixes a h).2,e,T,c,R,mem,⟨model,read⟩,emb⟩

include hw dc in
theorem gh_hull_in_cut (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (seed : Seed (M:=M) D R S)
    (ju : Ja_d (M:=M) S κ U) (tx : M.TransitiveSet X) (ta : M.TransitiveSet A)
    (ne : ∃ u, M.mem u A) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w) :
    ∃ B j, M.mem B U ∧ GhHullMap Z w X A B j := by
  obtain ⟨B,j,h⟩ := gh_hull_collapse Z hw dc tx ta ne ax small
  have hb := gh_counted_subset Z hw h.1 h.2.1 (show M.MemberSubset B B from fun _ => id)
  exact ⟨B,j,gh_hc_cut Z real wk reg seed ju hb,h⟩

#print axioms gh_hull_collapse
#print axioms gh_hull_in_cut
end UltimateL.Intro.RankMarker
