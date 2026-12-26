import UBOrdUnrestrictedHomComplement
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
def HighRawHom (w k A : M.Domain) : Prop :=
  ∃ p Q I F T C U, M.IsOrdinal p ∧
    Fseq_space_d J w w I ∧ M.IsCartesianProduct J Q w p ∧
    Fseq_space_d J w Q F ∧ Tree_d F T ∧ Fn0_d I C U ∧
    (∀ s n V, M.mem n w → Fn0_d n w s → Rd_entry_d s V U →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ:=M) X V ∧ Ed_complete_d k X V) ∧
    StrongPrefixHomogeneity Z w p Q F T U ∧
    ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q F T x ↔ M.mem x A)

include Z in
/-- No OD/real-parameter-free constraint on the input or output
tree. The actual countably complete raw system of the complement
and a high weak partition cardinal suffice for a κ-complete
system on the original payoff. -/
theorem high_hom_from_raw_complement {w R θ γ A D : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (supply : ∀ P, M.mem P θ → ∃ k, M.mem w k ∧ M.mem P k ∧ M.mem γ k ∧
      M.IsRegularCardinal J k ∧ GhWeakPartition Z w k)
    (th : Theta J R θ)
    (comp : ∀ x, M.mem x D ↔ M.mem x R ∧ ¬ M.mem x A)
    (raw : GhRawHom Z w θ D) : ∃ k, M.mem γ k ∧ M.mem w k ∧ HighRawHom Z w k A := by
  classical
  obtain ⟨P,Q,I,G,T,C,F,pt,index,pair,space,tree,tab,rows,hom,read⟩ := raw
  obtain ⟨k,wk,pk,γk,reg,weak⟩ := supply P pt
  have strong : StrongPrefixHomogeneity Z w P Q G T F := hom
  obtain ⟨p,Y,B,S,V,E,op,prod,bs,st,ef,meas,h,proj,_⟩ :=
    gh_unrestricted_homogeneous_witness Z real.1 dc (th.1.mem pt) index pair space tree tab rows strong read wk pk reg weak
  refine ⟨k,γk,wk,p,Y,I,B,S,V,E,op,index,prod,bs,st,ef,meas,h,fun x xf=>?_⟩
  have xr := (real.2 x).mpr (fn0_function_l (ZF.modelsKP Z) xf)
  exact (proj x xf).trans ⟨fun no=>Classical.byContradiction (fun na=>no ((comp x).mpr ⟨xr,na⟩)),
    fun xa xd=>((comp x).mp xd).2 xa⟩
#print axioms high_hom_from_raw_complement
end UltimateL.HODSeat.UBScaleSource
