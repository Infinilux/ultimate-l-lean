import UltimateL_WoodinGHSeedActualSource
import UltimateL_WoodinGHPrefixBase

/-! Combine actual seed protection with the Martin vote independently of
the size of the protected graph. The decomposition of E is still an input;
the result makes no assertion of Jensen readiness for the slices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_martin_vote_preserves_actual_seed {w R θ f g A S V E B κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A', GhIndexCell (M := M) R W i A' → GhPresented Z w R θ A')
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhActualSeedProtection Z w R θ f g A S V E B) :
    ∃ T D H X U u p, ∃ r : Fin 4 → M.Domain,
      GhIndexUnion (M := M) R T κ E ∧
      (∀ i, M.mem i κ → ∀ B', GhIndexCell (M := M) R T i B' → GhPresented Z w R θ B') ∧
      GhPointwiseChart Z w R θ κ D H ∧
      GhActualVote (M := M) w R κ H E X U u ∧
      Ed_nonprincipal_d (M := M) U ∧
      GhPrefixSlices (M := M) R κ T X U H u ∧
      Pair_d M p A R ∧ (∀ i, M.mem (r i) R) ∧
      GhSliceLarge (M := M) U R H u (fun Y =>
        ∃ Q V' F', Wc_map_d R Q V' F' ∧
          (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
            ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
          (∀ i, Rd_entry_d (r i) ([A,R,p,S].get i) F') ∧
          M.mem S V' ∧ M.mem R V' ∧ M.MemberSubset R V') := by
  obtain ⟨p,_,_,r,pr,_,_,_,names,keep⟩ := prot.retains
  obtain ⟨T,D,H,X,U,u,decomp,pres,chart,vote,free,slices,Y₀,yU,all⟩ :=
    gh_martin_vote_with_base Z real ad dc th ok small bad parts union prot.presented prot.included
  refine ⟨T,D,H,X,U,u,p,r,decomp,pres,chart,vote,free,slices,pr,(fun i => (names i).1),Y₀,yU,?_⟩
  intro d Y dy sl
  exact keep Y (all d dy Y sl).1 (all d dy Y sl).2

#print axioms gh_martin_vote_preserves_actual_seed
end UltimateL.Intro.RankMarker
