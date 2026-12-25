import UltimateL_WoodinKWFibreTable

/-! Each stem admits a direct refinement reading all bits at once.
The old OD parameter is formed before the upper part is refined, and
the set of successful refinements is internally definable and dense. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 760000
open LargeCardinal Pmax

set_predicate GhKWFibreInputs / ghKWFibreInputs_m (q P O E b t I s) in M :=
  ⟪ob_sat_l(q,P) ∧ ob_sat_l(q,O) ∧ ob_sat_l(q,E) ∧ ob_sat_l(q,b) ∧
    ob_sat_l(q,t) ∧ ob_sat_l(q,I) ∧ ob_sat_l(q,s)⟫

include Z in
theorem gh_kw_fibre_inputs (P O E b t I s : M.Domain) :
    ∃ q, GhKWFibreInputs (M:=M) q P O E b t I s := by
  obtain ⟨a₁,h₁⟩ := J.total P O
  obtain ⟨a₂,h₂⟩ := J.total a₁ E
  obtain ⟨a₃,h₃⟩ := J.total a₂ b
  obtain ⟨a₄,h₄⟩ := J.total a₃ t
  obtain ⟨a₅,h₅⟩ := J.total a₄ I
  obtain ⟨q,h₆⟩ := J.total a₅ s
  obtain ⟨u₅,hs⟩ := ob_pair_components_l Z q (ob_parameter_l Z q) h₆
  obtain ⟨u₄,hi⟩ := ob_pair_components_l Z q u₅ h₅
  obtain ⟨u₃,ht⟩ := ob_pair_components_l Z q u₄ h₄
  obtain ⟨u₂,hb⟩ := ob_pair_components_l Z q u₃ h₃
  obtain ⟨u₁,he⟩ := ob_pair_components_l Z q u₂ h₂
  obtain ⟨hp,ho⟩ := ob_pair_components_l Z q u₁ h₁
  exact ⟨q,hp,ho,he,hb,ht,hi,hs⟩

set_predicate GhKWFibreGood / ghKWFibreGood_m (P O S E b t I r) in M using Z,Z.1 :=
  ⟪∃ s∈S, ∃ F q X H, kpair0_sat_l(r,s,F) ∧ GhKWFibreInputs(q,P,O,E,b,t,I,s) ∧
    GhKWFibreCut(q,I,X) ∧ GhKWFibreTable(P,O,b,t,X,I,H) ∧ GhKWSettled(P,O,I,H,r)⟫

variable {w D U S E P O I b t : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w) (bp : M.mem b P)
    (name : Name_d M P t)
include f cc small bp name

theorem gh_kw_fibre_dense (p : M.Domain) :
    ∃ B, (∀ r, M.mem r B ↔ M.mem r P ∧ GhKWFibreGood (M:=M) P O S E b t I r) ∧
      Dense_d M P O P (fun r => M.mem r B) p := by
  obtainₛ B,read := ⟪r ∈ P | GhKWFibreGood(P,O,S,E,b,t,I,r)⟫
  refine ⟨B,read,fun a ap => ?_⟩
  obtain ⟨s,ss,F,fe,pair⟩ := (f.cond a).mp ap.1
  obtain ⟨q,input⟩ := gh_kw_fibre_inputs Z P O E b t I s
  obtain ⟨X,hX⟩ := gh_kw_fibre_cut Z q I
  obtain ⟨H,table⟩ := gh_kw_fibre_table Z P O b t X I
  obtain ⟨_,fam⟩ := table.1
  have reg := fun i C (hit : Rd_entry_d i C H) =>
    gh_kw_fibre_row_regular Z f.preorder bp name ((table.2 i C).mp hit).2
  obtain ⟨G,r,_,_,rg,below,yes⟩ := gh_kw_simultaneous Z f cc small fam reg ss
    (fn0_of_function_l K ((f.upper _).mp fe)) pair
  exact ⟨r,below,(read r).mpr ⟨below.1,s,ss,G,q,X,H,rg,input,hX,table,
    fun i _ C ic => (yes i C ic).imp id fun h z zp zr =>
      h z ⟨zp,fun eq => KP.mem_irrefl_d K P (eq ▸ zp),zr⟩⟩⟩

theorem gh_kw_fibre_meets {G : M.Domain → Prop} (gen : Generic_d M P O P G) :
    ∃ r, G r ∧ GhKWFibreGood (M:=M) P O S E b t I r := by
  obtain ⟨p,pg⟩ := gen.inhabited
  obtain ⟨B,read,dense⟩ := gh_kw_fibre_dense Z f cc small bp name p
  obtain ⟨r,rg,rb⟩ := gen.meets p pg B dense
  exact ⟨r,rg,((read r).mp rb).2⟩

#print axioms gh_kw_fibre_dense
#print axioms gh_kw_fibre_meets
end UltimateL.Intro.RankMarker
