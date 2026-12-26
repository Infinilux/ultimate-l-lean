import ColumnSolovayBuildExtra
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem graph_with_extra {w R f g x T A S F : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (tr : M.TransitiveSet T) (all : M.MemberSubset R T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃ D, M.MemberSubset D R ∧ ∀ (p z : M.Domain), M.mem p R → M.mem z R →
      ∀ (ψ : Rt_form_m 3) (sign : Bool), ActualExtra T x f g p z ψ sign →
        Rt_truth_d D R (chartMatrix ψ sign) (fun i=>[z,x,f,g,p].get i) := by
  obtain ⟨G,gf,go,anchors⟩ := gh_marked_surjection Z real idx all fn onto
  obtain ⟨D,P,sub,_,read,edge,wf⟩ := gh_forward_code Z real idx tr gf go
  have base := gh_trace_of_native_decoder_data Z real dc idx xr sub decode decode_closed
    ⟨P,T,G,A,S,wf,read,edge,anchors,ar,seed,⟨st,ready⟩,root⟩
  refine ⟨D,sub,fun p z pr zr ψ sign yes=> (chartMatrix_read ψ sign).mpr ⟨base,?_⟩⟩
  exact (actual_extra_read Z real dc idx sub read wf edge ⟨x,xr⟩ all ψ sign xr pr zr).mpr yes

#print axioms graph_with_extra
end EmptyBasis
end UltimateL.Intro.RankMarker
