import UltimateL_WoodinGHNormCanonicalTrace
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


/-- Two actual globally minimal successful graphs for the original
fixed test have the identical first omitted ordinal, even if their
native Jensen carriers and ambient Wadge ranking graphs differ. -/
theorem gh_norm_fixed_minimum_rank_unique {w R I x f g E A S U β ζ E' A' S' U' β' η : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I)
    (h : GhSlidingMinimum Z w R I x f g E A S U β ζ) (h' : GhSlidingMinimum Z w R I x f g E' A' S' U' β' η) :
    ζ=η := by
  obtain ⟨er,hit,min',_,_,_,_,_,_,_,_,_,_,_,X,α,W,rw,ez,_⟩ := h
  obtain ⟨fr,fhit,mf,_,_,_,_,_,_,_,_,_,_,_,X',α',W',rw',fe,_⟩ := h'
  have x' := (rw.1 E').mpr fr
  obtain ⟨j,ja,fj⟩ := rw.2.2.1.2.1 E' x'
  have rnk := ranked_wadge_agrees Z rw rw' E' j η fj fe
  have ⟨xe,za⟩ := rw.2.2.1.bound_l ez
  apply Eq.trans _ rnk
  rcases KP.ordinal_trichotomy_l K (rw.2.1.mem za) (rw.2.1.mem ja) with eq|lt|lt
  · exact eq
  · have strict := (rw.2.2.2.2 E xe E' x' ζ za j ja ez fj).mpr lt
    exact (gh_not_reverse_of_wadge_strict Z real words fr strict (mf E er hit)).elim
  · have strict := (rw.2.2.2.2 E' x' E xe j ja ζ za fj ez).mpr lt
    exact (gh_not_reverse_of_wadge_strict Z real words er strict (min' E' fr fhit)).elim

/-- Package ② for one canonical family at the original input's ordinal
ζ. No row of D is presumed to literally equal the originally supplied
E, and no identification of their Jensen carriers is used. The packed
strict comparison is independent of the chosen keep label and of the
proposed alternate rank presentation. -/
theorem gh_norm_canonical_fixed_packed {w R I x f g E A S U β ζ D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (words : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (old : GhSlidingMinimum Z w R I x f g E A S U β ζ) (canon : GhNormCanonical Z w R I x f g D) :
    ∃ r E' A' S' U' β' Good X C N W T,
      GhNormKeep Z w R I x f g D r E' ∧ GhSlidingMinimum Z w R I x f g E' A' S' U' β' ζ ∧
      (∀s, M.mem s Good ↔ ∃B, GhNormKeep Z w R I x f g D s B) ∧
      GhNormPackedRank Z w R f g D Good ζ X C N W T ∧
      ∀ η G' X' C' N' W' T', (∀s, M.mem s G' ↔ ∃B, GhNormKeep Z w R I x f g D s B) →
        GhNormPackedRank Z w R f g D G' η X' C' N' W' T' → T'=T := by
  obtain ⟨r,E',A',S',U',β',η,keep,cut⟩ :=
    gh_norm_family_minimum Z real ad dc idx words xr mn ⟨E,old.1,old.2.1⟩ canon.2.2.2
  obtain rfl := gh_norm_fixed_minimum_rank_unique Z real words old cut
  obtain ⟨Good,X,C,N,W,T,law,rk⟩ := gh_norm_family_packed_preorder Z real ad dc idx words xr mn keep cut
  refine ⟨r,E',A',S',U',β',Good,X,C,N,W,T,keep,cut,law,rk,?_⟩
  intro η G' X' C' N' W' T' law' rk'
  exact gh_norm_packed_comparison_unique Z real idx (fun s=>(law' s).trans (law s).symm) rk' rk

#print axioms gh_norm_fixed_minimum_rank_unique
#print axioms gh_norm_canonical_fixed_packed
end UltimateL.Intro.RankMarker