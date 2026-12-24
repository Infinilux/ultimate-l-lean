import UBScaleGoodBranchHull
import UBScaleBadRootClub
import UBScaleGoodRootedWitness
import UBScaleSignedBranchHull
import YesMetaZFC.Model.SetTheory.Internal.Collapse
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1500000 in
theorem good_branch_ground_sign {ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As
    Q V Zg Yg dg hg lg rg Fg Ag C ZZ W Y a b c' d' l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa q' : M.Domain}
    {φ : Formula 1 3} (hc : φ.FreeClosed) (sign : Bool) (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (O : Cond_order_d M Q V Q)
    (sh : GoodSh_tree_d Z ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg ZZ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z (signedQueryForce_m φ sign) link.tree a₀ Aa)
    (params : Jt_params_d ω X Q V C)
    (ωC : ∃ i, Rd_entry_d i ω C)
    (aC : ∃ i, Rd_entry_d i a₀ C)
    (natC : ∀ n, M.mem n ω → ∃ i, Rd_entry_d i n C)
    (fq' : M.IsSetFunctionFromTo I q' ω Yn) (branch' : Branch_d Fn Aa q')
    {aParam x : M.Domain} (projection : Fseq_recode_d I dx q' x)
    (avoid : ∀ N, M.MemberSubset N X → M.CardinalLessOrEqual I N ω →
      Fs_closed_d I ω fgood N → ¬ BadRoot φ sign N Q V ω a₀ aParam) :
    if sign then Formula.satisfies (⟨fun i=>[ω,aParam,x].get i,fun _=>ω⟩ : Env M 3) φ
      else ¬ Formula.satisfies (⟨fun i=>[ω,aParam,x].get i,fun _=>ω⟩ : Env M 3) φ := by
  obtain ⟨N,x',sub,count,_,good,fx,⟨h,t,z,q,un,vn,wn,cols⟩,wit⟩ :=
    rooted_good_signed_branch_witness_l Z (signedQueryForce_closed φ hc sign) hw src tr O sh gn joint link signed
      params ωC aC natC fq' branch'
  have eq := projection.unique_l I Z.1 cols.query
  subst x'
  have no := avoid N sub count good
  cases sign
  · intro falseSign
    exact no ⟨x,fx,wit,falseSign⟩
  · apply Classical.byContradiction
    intro falseSign
    exact no ⟨x,fx,wit,falseSign⟩

#print axioms good_branch_ground_sign
end UltimateL.HODSeat.UBScaleSource
