import UltimateL_WoodinGHUnionNorm
import UltimateL_WoodinGHUnionExitBound
import UltimateL_WoodinGHBoundedLayerBounds

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}

variable {ν ρ θ δ γ : M.Domain}

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ad : AD_d J)
  (dc : Dc_d J w) (th : Theta J R θ)
  (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
  (card : M.IsCardinal J δ)
  (lim : M.IsLimitOrdinal j) (wj : M.mem w j)
  (tr : M.TransitiveSet S) (lev : Ja_d S j L) (rl : M.mem R L)
  (check : GhLayerIndex (M:=M) w R L P η H) (rw : RankedWadge (D:=M) w R Q ν W)

include Z real idx ad dc th un height card in
set_option maxHeartbeats 1400000 in
theorem gh_layer_local_norm (ob : M.IsOrdinal b) (ne : ∃ x, M.mem x b)
    (bd : M.mem b δ) (cf : M.IsCofinality J γ δ) (bg : M.mem b γ) :
    GhLocalNorm Z w R θ b ∧ GhUnionClosed Z w R θ b := by
  have small i (ig : M.mem i γ) : GhUnionClosed Z w R θ i := by
    rcases gh_union_closed_or_cut Z real idx ad dc th un height card cf with all|early
    · exact all _ (cf.1.1.mem ig)
    · exact early.2 i ig
  obtain ⟨F,Y,fn,onto,pres,test⟩ := (gh_union_norm_iff Z real idx ad dc th un ob ne).mp
    ((height _).mp bd).1
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) b F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  refine ⟨gh_local_norm_of_fibers Z real ad dc th ob fn ob (fun _ => id)
    (fun i ib => small i (cf.1.1.transitive _ bg i ib)) ?_ onto,small b bg⟩
  exact fun _ ib => gh_union_norm_cell Z real ad dc th ob fn onto @cmp ib

include Z real idx ad dc th un height card lim wj lev rl check rw in
set_option maxHeartbeats 1600000 in
/-- The low outer height and the inner certificate alone supply the
seed presentation, the ordinal comparison and the native presentation
of the *entire* outer Jensen stage. No graph or ordinal norm is an input. -/
theorem gh_layer_present_stage
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (jt : Ja_d S b T) (eb : M.mem η b)
    (bd : M.mem b δ) (cf : M.IsCofinality J γ δ) (bg : M.mem b γ) :
    GhNativeCarrier Z w R θ f g T := by
  have tr := seed.transitive
  have al := ja_seed_l S P₀ lev.2 A (show M.mem A S by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  obtain ⟨i,_,ai⟩ := rw.2.2.1.2.1 A ((rw.1 A).mpr ar)
  have ie := (gh_layer_ambient_cut Z real ad lim wj tr lev rl check rw ai).mp al
  have ed := card.1.transitive _ bd _ eb
  have ap := gh_union_wadge_below Z real idx ad dc th un height rw ai (card.1.transitive _ ed _ ie)
  obtain ⟨_,_,_,_,base⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed ap
  obtain ⟨norm,closed⟩ := gh_layer_local_norm Z real idx ad dc th un height card jt.1 ⟨η,eb⟩ bd cf bg
  exact gh_native_jensen_with_local_norm Z real ad dc th idx norm (fun _ => id) closed base jt


include Z real idx ad dc th un height card lim wj lev rl check rw in
/-- At regular SCS height the test on this family is exact. Here b is
the genuine outer height, not the length of an arbitrary surjection. -/
theorem gh_layer_present_stage_iff
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (jt : Ja_d S b T) (eb : M.mem η b) (st : M.mem S T)
    (rd : GhReadyAt (M:=M) S T st)
    (cf : M.IsCofinality J δ δ) :
    GhNativeCarrier Z w R θ f g T ↔ M.mem b δ :=
  ⟨gh_layer_native_outer_bound Z real idx ad dc th un height jt st rd,
   fun bd => gh_layer_present_stage Z real idx ad dc th un height card lim wj lev rl check rw
     seed ar jt eb bd cf bd⟩

#print axioms gh_layer_present_stage_iff
#print axioms gh_layer_local_norm
#print axioms gh_layer_present_stage
end UltimateL.Intro.RankMarker
