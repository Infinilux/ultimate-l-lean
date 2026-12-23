import UltimateL_WoodinGHMoveRud
import UltimateL_WoodinGHShortLocal

/-! Updates preserve the relative assignment space in any rudimentarily
closed transitive set. The truth values on two such spaces agree on their
overlap, by comparison with their union. -/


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
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable {e c' m' x' α' β' X' E' a' s' t' p' z' : M.Domain}

include Z in
theorem gh_move_stable (tb : M.TransitiveSet B) (rd : Rd_closed_d B)
    (wb : M.mem w B) (xb : M.mem X B) (h : GhRelativeAssignments Z B w X E) :
    GhStableSpace Z w X E := by
  apply gh_short_stable Z tb rd wb xb
  intro f
  constructor
  · intro fe
    have fb := tb E h.1 f fe
    exact ⟨fb,fn0_of_function_l K ((h.2 f fb).mp fe)⟩
  rintro ⟨fb,fn⟩
  exact (h.2 f fb).mpr (fn0_function_l K fn)

theorem gh_move_common (left : GhStableSpace Z w X D) (right : GhStableSpace Z w X E)
    (pr : Sfm_d J w n F) (dg : Seval_d J X R D F n G) (eh : Seval_d J X R E F n H)
    (rn : M.mem r n) (fd : M.mem f D) (fe : M.mem f E) :
    Ssat_d J X R D F n r f ↔ Ssat_d J X R E F n r f := by
  obtainₛ U,join := ⟪D ∪ E⟫
  obtain ⟨V,tab⟩ := seval_exists_l J Z X R U F pr.2.1.1
  exact (gh_short_semantics Z left (fun a ad => (join a).mpr (.inl ad)) pr dg tab rn fd).trans
    (gh_short_semantics Z right (fun a ae => (join a).mpr (.inr ae)) pr eh tab rn fe).symm

#print axioms gh_move_stable
#print axioms gh_move_common
end UltimateL.Intro.RankMarker
