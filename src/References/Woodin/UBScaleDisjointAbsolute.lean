import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import UBScaleQueryFactor
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Two genuinely disjoint signed projections remain disjoint for
every new real in any full checked extension. Prove no branch in
their actual synchronized intersection tree, then transport its
actual ordinal rank (not pointwise absence of old projections). -/
theorem projection_disjoint_absolute_l {ω Γ Λ Y C₀ F G T S : M.Domain}
    (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct I Y ω Γ) (pair' : M.IsCartesianProduct I C₀ ω Λ)
    (space : Fseq_space_d I ω Y F) (space' : Fseq_space_d I ω C₀ G)
    (tree : Tree_d F T) (tree' : Tree_d G S)
    (disjoint : ∀ x, ¬ (Tp_projection_d I ω ω Y F T x ∧ Tp_projection_d I ω ω C₀ G S x))
    {N : Structure.{v}} (WN : N.Models ZF)
    (e : M.Domain→N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b=y)
    (hw' : N.IsOmega (e ω)) :
    ∀ x, ¬ (Tp_projection_d (kp_pair_l (ZF.modelsKP WN)) (e ω) (e ω) (e Y) (e F) (e T) x ∧
      Tp_projection_d (kp_pair_l (ZF.modelsKP WN)) (e ω) (e ω) (e C₀) (e G) (e S) x) := by
  obtain ⟨D,L,H,W,prod,words,wt,old,transport⟩ := tp_projection_inter_l Z hw pair pair' space space' tree tree'
  obtain ⟨d,left⟩ := tp_left_l I Z prod
  obtain ⟨α,R,rank⟩ := tree_rank_l Z hw (ZFC.dc_l I C hw) words wt (by
    intro q fq branch
    obtain ⟨x,fx,rec⟩ := ZF.fseq_compose_l I Z left.1 fq
    have proj : Tp_projection_d I ω ω L H W x := ⟨q,fq,branch,(left.projection_l I Z fq).mp rec⟩
    exact disjoint x ((old x).mp proj))
  intro x both
  obtain ⟨q,fq,branch,_⟩ := (transport N WN e inj full hw' x).mpr both
  exact (image_tree_rank_l Z WN e inj full rank).no_branch_l WN hw'
    (image_fseq_l Z WN e inj full hw hw' words) (image_tree_l e inj full wt) fq branch

#print axioms projection_disjoint_absolute_l
end UltimateL.HODSeat.UBScaleSource
