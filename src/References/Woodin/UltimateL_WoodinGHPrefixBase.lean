import UltimateL_WoodinGHPrefixAgreement

/-! An arbitrary already presented subrelation can be protected on a single measure-one set, independently of its size. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

include real ad dc th parts union in
theorem gh_union_with_base (base : GhPresented Z w R θ E) (ea : M.MemberSubset E A) :
    ∃ T, GhIndexUnion (M := M) R T κ A ∧
      (∀ i, M.mem i κ → ∀ B, GhIndexCell (M := M) R T i B → GhPresented Z w R θ B) ∧
      ∀ i, M.mem i κ → ∀ x, M.mem x E → Rd_entry_d i x T := by
  obtainₛ S,un := ⟪κ ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,x ∈ S | rd_entry0_sat_l(i,x,W) ∨ x ∈ E⟫ using J
  have pc : GhPointclass Z w R θ (fun x => M.mem x E) := ⟨E,base,fun _ _ => Iff.rfl⟩
  refine ⟨T,?_,?_,fun i ik x xe => (read i x).mpr
    ⟨(un i).mpr (.inl ik),(un x).mpr (.inr ((union x).mp (ea _ xe)).1),.inr xe⟩⟩
  · intro x
    constructor
    · intro xa
      obtain ⟨xr,i,ik,ix⟩ := (union x).mp xa
      exact ⟨xr,i,ik,(read i x).mpr ⟨(un i).mpr (.inl ik),(un x).mpr (.inr xr),.inl ix⟩⟩
    rintro ⟨xr,i,ik,ix⟩
    exact ((read i x).mp ix).2.2.elim (fun h => (union x).mpr ⟨xr,i,ik,h⟩) (ea x)
  intro i ik B col
  refine gh_index_member Z real col (gh_pc_congr Z (gh_pc_or Z real ad dc th
    (gh_pc_index_level Z real parts ik) pc) ?_)
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact ⟨fun h => (read i x).mpr ⟨(un _).mpr (.inl ik),(un _).mpr (.inr xr),h⟩,
    fun h => ((read i x).mp h).2.2⟩

include real ad dc th ok small bad parts union in
theorem gh_martin_vote_with_base (base : GhPresented Z w R θ E) (ea : M.MemberSubset E A) :
    ∃ T D H X U f, GhIndexUnion (M := M) R T κ A ∧
      (∀ i, M.mem i κ → ∀ B, GhIndexCell (M := M) R T i B → GhPresented Z w R θ B) ∧
      GhPointwiseChart Z w R θ κ D H ∧ GhActualVote (M := M) w R κ H A X U f ∧
      Ed_nonprincipal_d (M := M) U ∧ GhPrefixSlices (M := M) R κ T X U H f ∧
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R H f d Y →
        M.MemberSubset E Y ∧ M.MemberSubset Y A := by
  obtain ⟨T,law,each,fixed⟩ := gh_union_with_base Z real ad dc th parts union base ea
  obtain ⟨D,H,X,U,f,ch,vote,free,slices⟩ :=
    gh_martin_union_vote Z real ad dc th ok small bad each law
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨B,bu,keep⟩ := gh_prefix_retained Z ok slices wk
  refine ⟨T,D,H,X,U,f,law,each,ch,vote,free,slices,B,bu,?_⟩
  intro d db Y sl
  refine ⟨?_,gh_prefix_no_extra Z ok law slices (vote.2.1.1.1 B bu d db) sl⟩
  intro x xe
  exact keep d db Y sl x ((law x).mp (ea x xe)).1 w (.inr rfl) (fixed w wk x xe)

#print axioms gh_union_with_base
#print axioms gh_martin_vote_with_base
end UltimateL.Intro.RankMarker
