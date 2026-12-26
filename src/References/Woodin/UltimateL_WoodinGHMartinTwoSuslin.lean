import UltimateL_WoodinGHMartinRawAssembly
import UltimateL_WoodinGHMartinPositiveProjection
import UltimateL_WoodinGHSCSCarrierSeparation
import UltimateL_WoodinGHTraceDualScale

/-! The forward Martin--Steel homogeneous tree theorem in the actual
model. Select just one set of charts, run Claim 3 on its own ballots,
and use their native concentration and joint completeness for the
closed constant-code pullback. There is no projection hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Maximality
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2100000 in
theorem gh_martin_of_small_suslin_cosuslin {w R θ A D P P' : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (neg : ∀ x, M.mem x D ↔ M.mem x R ∧ ¬ M.mem x A)
    (pt : M.mem P θ) (qt : M.mem P' θ)
    (positive : GhOrdinaryProjection Z w P A) (dual : GhOrdinaryProjection Z w P' D) :
    GhPresented Z w R θ A ∧ GhRawHom Z w θ A := by
  obtain ⟨I,e,C,δ,Q,H,T,G,p,η,Y,N,input,charts⟩ :=
    gh_ms_shared_ballot_inputs_of_dual Z real th ad dc sub neg pt qt positive dual
  obtain ⟨W₀,ρ,J₁,V,g,L,U,X,F₀,F,W,source,common,ordη,fr,rule,ws,yf,scores⟩ := charts.source
  obtain ⟨Q₀,T₀,J₀,ord,pair,chart,trans,unpack,dual',pf,digits⟩ := charts.dual
  obtain ⟨E₀,O,clock⟩ := gh_clock_exists Z real.1
  refine gh_ms_presented_of_positive_projection Z real ad dc th clock input sub ?_
  intro σ σC k l U V kw kp lw kl ur vr
  have σr := ((input.good σ).mp σC).1
  have σf := fn0_of_function_l K ((real.2 σ).mp σr)
  have node n (nw : M.mem n w) (np : ∃ i, M.mem i n) := by
    have live : ∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x C ∧ GhMSPaste Z w n σ u x := by
      obtain ⟨u,ur,paste⟩ := gh_martin_tail_of_stem Z real nw σr (fun _ _ _ => Iff.rfl)
      exact ⟨u,ur,σ,σr,σC,paste⟩
    exact input.node n σ nw np σf live
  exact gh_martin_positive_projection Z real input.histories input.numbering input.monotone clock ad dc input.good
    source common ordη fr rule ws yf scores ord pair input.dual_letters input.dual_words chart trans unpack dual'
    pf input.gate digits kw kp lw kl (node k kw kp) (node l lw (kp.imp fun i hi => kl i hi)) ur vr

theorem gh_martin_local_small {w R θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) :
    GhLocalSmallMartin Z w R θ := by
  intro A D sub neg P Q pt qθ pos dual
  exact (gh_martin_of_small_suslin_cosuslin Z real ad dc th sub neg pt qθ pos dual).2

/-- Arbitrarily large ordinal alphabets in the two ordinary Suslin
representations are allowed: the existing actual branch compression
shrinks each separately below Θ before the Martin game. -/
theorem gh_martin_two_suslin {w R θ A : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (two : GhTwoSuslin Z w R A) :
    GhPresented Z w R θ A ∧ GhRawHom Z w θ A := by
  obtain ⟨sub,D,P,Q,neg,po,pos,qo,dual⟩ := two
  obtain ⟨P',pt,pos'⟩ := gh_small_suslin_projection Z real th po pos
  obtain ⟨Q',qt,dual'⟩ := gh_small_suslin_projection Z real th qo dual
  exact gh_martin_of_small_suslin_cosuslin Z real ad dc th sub neg pt qt pos' dual'

theorem gh_martin_relative_scs :
    GhForRelative fun D R => ∀ w θ,
      Baire_d (kp_pair_l (ZF.modelsKP D)) w R → AD_d (kp_pair_l (ZF.modelsKP D)) →
      Dc_d (kp_pair_l (ZF.modelsKP D)) w → Theta (kp_pair_l (ZF.modelsKP D)) R θ →
      ∀ B, GhTwoSuslin D w R B → GhPresented D w R θ B := by
  intro V C _ _ ω R A S _ _ _ seed D w θ real ad dc th B two
  exact (gh_martin_two_suslin (la_model_zf_l S (ZFC.models_zf_l C) seed.transitive) real ad dc th two).1


/-- The Steel--Trang route now needs only the source-specific carrier
reflection. The homogeneous-tree premise is the theorem above. -/
theorem gh_separation_of_scs_carrier
    (reflects : GhForRelative fun {M} Z R => ∀ w x f g,
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → M.mem x R →
      Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g → GhSCSCarrierReflection Z w R x f g) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_scs_carrier_martin reflects gh_martin_relative_scs


#print axioms gh_separation_of_scs_carrier
#print axioms gh_martin_of_small_suslin_cosuslin
#print axioms gh_martin_local_small
#print axioms gh_martin_two_suslin
#print axioms gh_martin_relative_scs
end UltimateL.Intro.RankMarker
