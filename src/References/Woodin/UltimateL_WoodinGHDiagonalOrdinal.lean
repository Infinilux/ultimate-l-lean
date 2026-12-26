import UltimateL_WoodinGHDiagonalComplete
import UltimateL_SteelForcingLift

/-! Recode the extra track below Θ. If the family of rows can
describe every presented complement at its own code, the diagonal
cannot itself be presented. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable (th : Theta J R θ) (et : M.mem η θ)
    (pair : M.IsCartesianProduct J Q w η) (fs : Fseq_space_d J w Q F)

include real dc th et pair fs in
theorem gh_diagonal_ordinal (fn : M.IsSetFunction J L) :
    ∃ E, M.MemberSubset E R ∧
      (∀ x, M.mem x R → (M.mem x E ↔ GhDiagonalPath Z w Q F L x)) ∧
      ∃ P, M.mem P θ ∧ GhOrdinaryProjection Z w P E := by
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtainₛ A,prod := ⟪w × Q⟫ using J
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 A
  obtain ⟨S,tree,read⟩ := gh_diagonal_projection Z dc real.1 idx pair prod fs hs zero ow fn
  obtainₛ E,law := ⟪x ∈ R | tp_projection_sat_l(w,w,A,H,S,x)⟫ using J
  obtain ⟨P,e,pt,_,inj⟩ := gh_packed_letters Z pair real th et
  obtainₛ D,pr := ⟪w × P⟫ using J
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨_,lift⟩ := exists_coord_inj Z prod pr inj
  obtain ⟨T,tr,_,same⟩ := recode_tree_of_inj Z real.1 lift hs gs tree
  refine ⟨E,fun x xe => ((law x).mp xe).1,
    fun x xr => (law x).trans ((and_iff_right xr).trans (read x)),P,pt,D,G,T,pr,gs,tr,?_⟩
  intro x xf
  exact (same x).trans ((law x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))).symm

def GhDiagonalCodes (w R θ Q F L : M.Domain) : Prop :=
  ∀ Y, M.MemberSubset Y R → GhPresented Z w R θ Y →
    ∃ x, M.mem x R ∧ (GhDiagonalPath Z w Q F L x ↔ M.mem x Y)

include real ad dc th et pair fs in
theorem gh_diagonal_omission (fn : M.IsSetFunction J L)
    (codes : GhDiagonalCodes Z w R θ Q F L) :
    ∃ E P, M.MemberSubset E R ∧ M.mem P θ ∧ GhOrdinaryProjection Z w P E ∧
      ¬ GhPresented Z w R θ E ∧ ¬ GhMeasureCover Z w R P := by
  obtain ⟨E,er,diag,P,pt,pr⟩ := gh_diagonal_ordinal Z real dc th et pair fs fn
  have no : ¬ GhPresented Z w R θ E := by
    intro pres
    obtainₛ Y,comp := ⟪x ∈ R | x ∉ E⟫
    obtain ⟨x,xr,code⟩ := codes Y (fun x xy => ((comp x).mp xy).1)
      (gh_plain_complement Z real ad dc th pres comp).1
    have impossible := (diag x xr).trans (code.trans ((comp x).trans (and_iff_right xr)))
    exact (fun h => h (impossible.mpr h)) (fun xe => impossible.mp xe xe)
  refine ⟨E,P,er,pt,pr,no,?_⟩
  obtain ⟨_,_,_,prod,space,tree,proj⟩ := pr
  exact fun cover => no (gh_wilson_tree Z dc real ad th pt prod space cover er tree proj)

#print axioms gh_diagonal_ordinal
#print axioms gh_diagonal_omission
end UltimateL.Intro.RankMarker
