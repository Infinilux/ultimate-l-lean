import UltimateL_WoodinGHTinyDerivation
import UltimateL_WoodinGHJointHit

/-! Nonvacuity of the diagonal. In the common upper carrier the OD real has
a genuine minimum hit, and even that hit is strictly above ω+1. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {β θ : M.Domain}

include real in
theorem gh_tiny_above (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (frame : GhCutFrame Z Y w q x α X E) (xr : M.mem x R) (miss : ¬ GhHfHeight Z w q) :
    ∃ β, M.SuccessorOf β w ∧ M.mem β α := by
  have no : ¬ M.SuccessorOf α w := fun s => miss ((gh_hf_height Z frame).mpr s)
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
  have wa := gh_real_rank_above_omega Z real ty ry xy rank xr xx
  obtain ⟨β,suc⟩ := KP.exists_successor K w
  refine ⟨β,suc,?_⟩
  rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (real.1.isOrdinal K) suc)
      (rank.ordinal_l xy) with eq|lt|gt
  · exact (no (eq ▸ suc)).elim
  · exact lt
  rcases (suc α).mp gt with aw|e
  · exact (KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive α aw w wa)).elim
  exact (KP.mem_irrefl_d K w ((e w).mp wa)).elim

include real wk reg ar seed ju in
theorem gh_tiny_joint_miss (joint : GhJointHit Z w R θ U T Y) :
    ∃ x, M.mem x R ∧ Od_d x ∧ (∃ q α X E, GhMinimumHit Z Y w x q α X E) ∧
      ∀ q α X E, GhCutFrame Z Y w q x α X E →
        (∃ β, M.SuccessorOf β w ∧ M.mem β α) ∧ ¬ M.mem X U ∧ ¬ M.mem E U := by
  obtain ⟨x,xr,od,miss⟩ := gh_tiny_obstruction Z real wk reg
  obtain ⟨uY,_,wy,ty,ry,_,_,⟨H,hr,hy,hu⟩,read⟩ := joint
  have uy := ty U uY
  refine ⟨x,xr,od,(read x xr).mp od,?_⟩
  intro q α X E frame
  have hit := (gh_cut_frames Z ty ry real.1 wy).mpr ⟨α,X,E,frame⟩
  have no := miss A S U ar seed ju Y q ty ry uy hit
  refine ⟨gh_tiny_above Z real ty ry frame xr no,fun xu => no ((gh_hf_height Z frame).mpr
    ((gh_hf_rank_iff Z real wk reg ar seed ju ty ry uy frame xr hr hy hu).mp xu)),?_⟩
  intro eu
  exact no ((gh_hf_support_iff Z real wk reg ar seed ju ty ry uy hit xr hr hy hu).1.mpr
    ((gh_cut_space_iff Z ty frame).mpr eu))

include real wk reg ar seed ju in
theorem gh_tiny_joint_exists (th : Theta J R θ) (br : M.MemberSubset B R)
    (st : Seed (M:=M) B R T) (all : ∀ y, La_d T y) (kt : M.mem κ θ) :
    ∃ Y x q α X E β, GhJointHit Z w R θ U T Y ∧ M.mem x R ∧ Od_d x ∧
      GhMinimumHit Z Y w x q α X E ∧ M.SuccessorOf β w ∧ M.mem β α ∧
        ¬ M.mem X U ∧ ¬ M.mem E U := by
  obtain ⟨Y,joint⟩ := gh_joint_hit_exists Z real ar seed ju th br st all kt
  obtain ⟨x,xr,od,⟨q,α,X,E,hit⟩,miss⟩ := gh_tiny_joint_miss Z real wk reg ar seed ju joint
  obtain ⟨⟨β,suc,lt⟩,xu,eu⟩ := miss q α X E hit.1
  exact ⟨Y,x,q,α,X,E,β,joint,xr,od,hit,suc,lt,xu,eu⟩

#print axioms gh_tiny_above
#print axioms gh_tiny_joint_miss
#print axioms gh_tiny_joint_exists
end UltimateL.Intro.RankMarker
