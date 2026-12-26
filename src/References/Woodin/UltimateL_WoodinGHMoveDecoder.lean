import UltimateL_WoodinGHMoveSingle

/-! Reduction of the decoder goal for a real given by a partial
single-valued existential computation. The initial index need not itself
be countable. -/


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

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (real : Baire_d J w R)

local_alias "Out" => ghMovePat (.existsE ψ) cl
variable (oq : M.IsOrdinal q) (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w)
    (dq : M.MemberSubset δ q) (xr : M.mem x R)

variable (ad : AD_d J) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx dl oq od sd dq xr in
set_option maxHeartbeats 1600000 in
theorem gh_move_decoder (ex : ∃ t, Pat.denote (ja_env_l q) x t)
    (single : GhMoveSingle Z ψ cl w R δ q) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨_,ord,_,_,small,_,graph⟩ := gh_move_graph Z dc ψ cl dl real oq od sd dq xr ex single
  exact gh_hull_decoder Z real ad dc th idx xr (ghMoveMatrix (.existsE ψ))
    (gh_move_matrix_closed (.existsE ψ) cl) (gh_move_matrix_delta (.existsE ψ)) ord small graph

include dl oq od sd dq in
theorem gh_move_not_single {I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g)
    (ex : ∃ t, Pat.denote (ja_env_l q) x t) : ¬ GhMoveSingle Z ψ cl w R δ q :=
  fun single => gap.miss (gh_move_decoder Z gap.dc ψ cl dl gap.real oq od sd dq gap.xr
    gap.ad gap.theta gap.idx ex single)

#print axioms gh_move_decoder
#print axioms gh_move_not_single
end UltimateL.Intro.RankMarker
