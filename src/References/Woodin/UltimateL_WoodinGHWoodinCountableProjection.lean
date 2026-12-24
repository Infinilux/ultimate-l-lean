import UltimateL_WoodinGHWoodinProjectionCode
import UltimateL_WoodinGHWoodinProductActualForward
import UltimateL_WoodinGHWoodinActualCapacity
import UltimateL_WoodinGHWoodinPairParameters
import UltimateL_WoodinGHWoodinDiagonalCode

/-! # The projection theorem for the original HOD[r] code
The only model-specific assumptions are the stated AD+DC background,
the fine countably complete ultrafilter on countable samples and, at
this stage, the external countability used for the extra collapse.
No Boolean chart, intermediate model, generic or forcing equivalence
is an argument. The output is a single genuine code in the same HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem gh_woodin_countable_projection {w R S I U r f g c : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d r U) (idx : Kc_index_d J w f g) (hc : Hb_d r c) (valid : GhWideCode Z w S c)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ t, Hb_d r t ∧ GhWideCode Z w S t ∧
      ∀ x, M.mem x R → (GhWideCodeRead Z w S t x ↔ GhWideProjection Z w R S c f g x) := by
  obtain ⟨P,F,params,pairs⟩ := gh_wide_local_parameters Z r I
  have os' i p (ip : Rd_entry_d i p F) : Ob_d p i :=
    (ob_pair_components_l Z p (ob_parameter_l Z p) ((pairs i p).mp ip).2).2
  obtain ⟨B,O,z,L,C,chart⟩ := gh_wide_fibre_sections Z real.1 space params os'
  have os (i : Index I) := os' _ _ (param_entry params i)
  obtain ⟨W,d,wr,_,cap,_,rows⟩ := actual_capacity_section Z real ad dc params u B
    (fun i => small i.val i.property) (fun i => (chart i).1)
  obtain ⟨A,ar⟩ := constant_section (F:=F) Z S (fun _ p _ => gh_wide_fseq_hod Z real.1 space p)
  obtain ⟨s,sr,_,_,_,_⟩ := diagonal_code Z real.1 dc params u cc space pairs ou hc valid
  obtain ⟨a,b,fr,gr,_,_⟩ := pair_parameter_sections Z real.1 dc params u cc idx
  have fine' (x) (xr : M.mem x R) : Large I U (fun i => M.mem x i.val) := by
    obtain ⟨A,au,ax⟩ := fine x xr
    exact ⟨A,au,fun i h => ax i.val h⟩
  apply projection_code Z real ad dc space params u cc ou (ob_parameter_l Z r) pairs
    B O z L C W A s a b d chart wr ar sr fr gr (fun i => (rows i).2.1) fine'
  exact fun _ xr yes => actual_forward Z real dc space params u cc B O z L C W A s a b d os chart
    wr ar sr fr gr cap idx fine' count xr yes

#print axioms gh_woodin_countable_projection
end UltimateL.Intro.RankMarker
