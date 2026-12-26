import UBScaleGoodBranchHull
import UBScaleBadRootClub
import UBScaleRootedWitness
import UBScaleSignedBranchHull
import YesMetaZFC.Model.SetTheory.Internal.Collapse
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1500000 in
theorem rooted_good_signed_branch_witness_l {ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As
    Q V Zg Yg dg hg lg rg Fg Ag C ZZ W Y a b c' d' l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa q' : M.Domain}
    {φ : Formula 1 7} (hc : φ.FreeClosed) (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (O : Cond_order_d M Q V Q)
    (sh : GoodSh_tree_d Z ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg ZZ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z φ link.tree a₀ Aa)
    (params : Jt_params_d ω X Q V C)
    (ωC : ∃ i, Rd_entry_d i ω C)
    (aC : ∃ i, Rd_entry_d i a₀ C)
    (natC : ∀ n, M.mem n ω → ∃ i, Rd_entry_d i n C)
    (fq' : M.IsSetFunctionFromTo I q' ω Yn) (branch' : Branch_d Fn Aa q') :
    ∃ N x, M.MemberSubset N X ∧ M.CardinalLessOrEqual I N ω ∧ Fc_closed_d I ω T K N ∧ Fs_closed_d I ω fgood N ∧
      Fn0_d ω ω x ∧ (∃ h t z q un vn wn, Nr_cols_d Z an bn cn dn ln rn dx dh q' x h t z q un vn wn) ∧
      RootedShellWitness φ N Q V ω a₀ x := by
  obtain ⟨N,cN,RN,D,H,x,e,f,un,vn,wn,model,elem,count,closed,good,fx,fe,ff,fu,fv,fw,cols,run,root,constants,
      filt,accepted,inhull,directed,hits⟩ :=
    good_signed_branch_hull_l Z hw O sh gn joint link signed params fq' branch'
  have ωN : M.mem ω N := ωC.elim fun i h => constants i ω h
  have aN : M.mem a₀ N := aC.elim fun i h => constants i a₀ h
  have QN : M.mem Q N := params.conditions.elim fun i h => constants i Q h
  have VN : M.mem V N := params.order.elim fun i h => constants i V h
  have allNat : M.MemberSubset ω N := fun n hn => (natC n hn).elim fun i h => constants i n h
  obtain ⟨h,t,z,q,cols⟩ := cols
  exact ⟨N,x,model.subset,count,closed,good,fx,⟨h,t,z,q,un,vn,wn,cols⟩,
    rooted_hull_witness_l Z hw src tr model elem allNat ωN QN VN aN filt accepted inhull directed hits
      fe ff fu fv fw run hc root⟩


#print axioms rooted_good_signed_branch_witness_l
end UltimateL.HODSeat.UBScaleSource
