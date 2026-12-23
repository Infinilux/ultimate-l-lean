import UltimateL_WoodinGHShortClub

/-! A single bounded rank suffices at the first exit. The graph is made
on the actual Ready level witnessing the new decoder. -/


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

variable {D m k c u y l : M.Domain}

variable {θ f g : M.Domain} (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R)

include real ar seed ad dc th idx ok small bad pA xr in
theorem gh_short_decoder_below (bk : M.mem b κ) (level : Ja_d (M:=M) S b T)
    (ready : ∃ st : M.mem S T, GhReadyAt (M:=M) S T st)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (root : GhNativeRootDecoder (M:=M) T x φ) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨E,P,F,pres,wf,rd,edge,lit⟩ :=
    gh_presented_jensen_below_first_exit Z real ad dc th idx ok small bad ar seed pA bk level
  have sub : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun c ce => ((law c).mp ce).1
  exact ⟨φ,cl,E,gh_trace_of_native_decoder_data Z real dc idx xr sub φ cl
    ⟨P,T,F,A,S,wf,rd,edge,lit,ar,seed,ready,root⟩,pres⟩

include real ar seed ju ad dc th idx ok small bad pA xr in
theorem gh_short_exit (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨_,_,H,hc,read⟩ := gh_short_club Z real wk reg ar seed ju ty uy h xu
  obtain ⟨b,bh,_⟩ := hc.2 w wk
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  have bk := hc.1.1 b bh
  have lev : Ja_d (M:=M) S b T := ⟨ok.mem bk,jt⟩
  obtain ⟨_,ready,_,root⟩ := read b bh T lev
  exact gh_short_decoder_below Z real ar seed ad dc th idx ok small bad pA xr bk lev ready
    ghShortDecode gh_short_closed root

#print axioms gh_short_decoder_below
#print axioms gh_short_exit
end UltimateL.Intro.RankMarker
