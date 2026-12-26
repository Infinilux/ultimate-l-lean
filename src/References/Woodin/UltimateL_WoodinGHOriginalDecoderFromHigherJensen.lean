import UltimateL_WoodinGHRootCertificateSubcarrier

/-! A presented genuine Jensen level strictly above the least passing
one is enough. The higher level need not itself satisfy the root or
ready test, and no extra cofinality or Martin vote is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_original_decoder_from_higher_presented_jensen
    {w R θ f g A S β γ T U x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (lt : M.mem β γ) (lo : Ja_d (M := M) S β T) (hi : Ja_d (M := M) S γ U)
    (native : GhNativeCarrier Z w R θ f g U)
    (trT : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have tu := ja_mem_l S (ZF.models_kpi_l Z) lt lo.2 hi.2
  have rt : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT R (trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨E,Q,H,pres,wf,rd,edge,lit⟩ :=
    gh_native_carrier_of_named_transitive_subcarrier Z real ad dc th idx native tu trT rt
  have sub : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun c ce => ((law c).mp ce).1
  exact ⟨decode,decode_closed,E,
    gh_trace_of_native_decoder_data Z real dc idx xr sub decode decode_closed
      ⟨Q,T,H,A,S,wf,rd,edge,lit,ar,seed,⟨st,ready⟩,root⟩,pres⟩

#print axioms gh_original_decoder_from_higher_presented_jensen
end UltimateL.Intro.RankMarker
