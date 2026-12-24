import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! Given the actual collapse surjection in the extension, keep its
first occurrences and rank them by the true ordinal order. This
supplies an explicit internal recipe for the bijection, not an
arbitrary outward choice of a bijection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonFirstAppearance / ghLarsonFirstAppearance_m (F i) in M :=
  ⟪∃ a, rd_entry0_sat_l(i,a,F) ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(j,a,F)⟫

include Z in
/-- The first occurrences, as a set of indices, carry a literal
restriction of the surjection which is already a bijection. -/
theorem gh_larson_first_appearance_restriction {Ω A F : M.Domain}
    (ord : M.IsOrdinal Ω) (ff : M.IsSetFunctionFromTo J F Ω A)
    (onto : M.IsSetSurjectiveOnto J F Ω A) :
    ∃ S t, (∀ i, M.mem i S ↔ M.mem i Ω ∧ GhLarsonFirstAppearance F i) ∧
      M.IsSetBijectionFromTo J t S A ∧
      ∀ i a, Rd_entry_d i a t ↔ M.mem i S ∧ Rd_entry_d i a F := by
  obtainₛ S,read := ⟪i ∈ Ω | GhLarsonFirstAppearance(F,i)⟫
  have small : M.MemberSubset S Ω := fun i iS => ((read i).mp iS).1
  obtainₛ t,cut := ⟪F ↾ S⟫ using J
  have tf := cut.isSetFunctionFromTo ff small
  have minOf {i a} (iS : M.mem i S) (ia : Rd_entry_d i a F) : ∀ j, M.mem j i → ¬ Rd_entry_d j a F := by
    obtain ⟨_,b,ib,first⟩ := (read i).mp iS
    exact ff.1.2 i b a ib ia ▸ first
  refine ⟨S,t,read,⟨⟨tf,?_⟩,?_⟩,cut.2⟩
  · intro i j a ia ja
    obtain ⟨iS,iF⟩ := (cut.2 i a).mp ia
    obtain ⟨jS,jF⟩ := (cut.2 j a).mp ja
    rcases ord.compare_eq_l Z.1 (small i iS) (small j jS) with eq|lt|gt
    · exact eq
    · exact (minOf jS jF i lt iF).elim
    · exact (minOf iS iF j gt jF).elim
  · intro a aa
    obtain ⟨i,iw,ia⟩ := onto a aa
    obtainₛ V,v := ⟪j ∈ Ω | rd_entry0_sat_l(j,a,F)⟫
    obtain ⟨j,jv,least⟩ := KP.mem_minimal_exists_d K ⟨i,(v i).mpr ⟨iw,ia⟩⟩
    obtain ⟨jw,ja⟩ := (v j).mp jv
    have first : ∀ k, M.mem k j → ¬ Rd_entry_d k a F := fun k kj ka =>
      least k ((v k).mpr ⟨ord.transitive j jw k kj,ka⟩) kj
    have js := (read j).mpr ⟨jw,a,ja,first⟩
    exact ⟨j,js,(cut.2 j a).mpr ⟨js,ja⟩⟩

include Z in
/-- Enumerate the surjection's values in order of first appearance.
The rank and entry laws specify how to reconstruct the bijection
from the actual surjection without a new external input. -/
theorem gh_larson_first_appearance_bijection {Ω A F : M.Domain}
    (card : M.IsCardinal J Ω) (ff : M.IsSetFunctionFromTo J F Ω A)
    (onto : M.IsSetSurjectiveOnto J F Ω A) (lower : M.CardinalLessOrEqual J Ω A) :
    ∃ S r g,
      (∀ i, M.mem i S ↔ M.mem i Ω ∧ GhLarsonFirstAppearance F i) ∧
      Or_subset_rank_d J S Ω r ∧ M.IsSetBijectionFromTo J g Ω A ∧
      ∀ n a, Rd_entry_d n a g ↔ ∃ i, Rd_entry_d i n r ∧ Rd_entry_d i a F := by
  obtain ⟨S,t,read,tb,restrict⟩ := gh_larson_first_appearance_restriction Z card.1 ff onto
  have small : M.MemberSubset S Ω := fun i iS => ((read i).mp iS).1
  obtain ⟨α,r,rk⟩ := or_subset_rank_l J Z card.1 small
  have αΩ := (or_subset_rank_below_l J Z card.1 small rk).2
  obtain ⟨u,ub⟩ := ZF.exists_inverseBijection Z J tb
  obtain ⟨j,jf⟩ := lower
  obtain ⟨b,bf⟩ := ZF.exists_compositionInjection Z J jf ub.1
  have Ωα := ZF.exists_compositionInjection Z J bf rk.2.1.1
  have eq : α = Ω := by
    rcases KP.ordinal_trichotomy_l K rk.1 card.1 with eq|lt|gt
    · exact eq
    · exact (ZF.cardinal_not_le_member_l J Z card lt Ωα).elim
    · exact (KP.mem_irrefl_d K Ω (αΩ Ω gt)).elim
  subst α
  obtain ⟨h,hb,inv⟩ := ZF.exists_inverseBijectionWithPairs Z J rk.2.1
  obtainₛ g,gf,graph := ⟪t ∘ h⟫ via hb.1.1, tb.1.1
  have gb : M.IsSetBijectionFromTo J g Ω A := by
    refine ⟨⟨gf,?_⟩,?_⟩
    · intro i j a ia ja
      obtain ⟨_,k,ik,ka⟩ := (graph i a).mp ia
      obtain ⟨_,l,jl,la⟩ := (graph j a).mp ja
      exact hb.1.2 i j k ik ((tb.1.2 l k a la ka) ▸ jl)
    · intro a aa
      obtain ⟨i,iS,ia⟩ := tb.2 a aa
      obtain ⟨n,nΩ,ni⟩ := hb.2 i iS
      exact ⟨n,nΩ,(graph n a).mpr ⟨nΩ,i,ni,ia⟩⟩
  refine ⟨S,r,g,read,rk,gb,fun n a => ⟨?_,?_⟩⟩
  · intro na
    obtain ⟨_,i,ni,ia⟩ := (graph n a).mp na
    exact ⟨i,(inv n i).mp ni,((restrict i a).mp ia).2⟩
  · rintro ⟨i,ir,ia⟩
    have nt := rk.2.1.1.1.output_mem_of_pairMember ir
    have iS := rk.2.1.1.1.input_mem_of_pairMember ir
    exact (graph n a).mpr ⟨nt,i,(inv n i).mpr ir,(restrict i a).mpr ⟨iS,ia⟩⟩

#print axioms gh_larson_first_appearance_restriction
#print axioms gh_larson_first_appearance_bijection
end UltimateL.Intro.RankMarker
