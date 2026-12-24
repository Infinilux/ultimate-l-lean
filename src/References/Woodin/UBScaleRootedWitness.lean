import UBScaleBranchMatrix
import UBScaleSignedBranchHull
import YesMetaZFC.Model.SetTheory.Internal.Collapse
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Actual finite formula witness supplied by a rooted name-tree branch.
All rows use one name and one filter in the very same transitive
Mostowski collapse of the enumerated hull N. -/
noncomputable def RootedShellWitness (φ : Formula 1 7) (N Q T ω a₀ x : M.Domain) : Prop :=
  ∃ B F Q' T' a₀' H' b' τ' p', M.TransitiveSet B ∧ Mc_iso_d N B F ∧
    Rd_entry_d Q Q' F ∧ Rd_entry_d T T' F ∧ Rd_entry_d ω ω F ∧ Rd_entry_d a₀ a₀' F ∧
    GlobalShellFilter Q' T' B H' ∧ M.mem b' H' ∧ M.mem p' H' ∧ M.mem τ' B ∧
    shellSat B φ (fun i=>[Q',T',ω,a₀',b',τ',p'].get i) ∧
    shellSat B shellName_m (fun i=>[Q',τ'].get i) ∧
    ∀ i y, M.mem i ω → M.mem y ω → Rd_entry_d i y x →
      ∃ q', M.mem q' H' ∧ shellSat B shellRow_m (fun l=>[Q',T',b',τ',i,y,q'].get l)

set_option maxHeartbeats 1500000 in
theorem rooted_hull_witness_l {ω c X R N d S Q T a₀ D H e f x u v w : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (model : Ssub_d I c d X R N S) (elem : Selem_d I ω c d)
    (allNat : M.MemberSubset ω N) (ωN : M.mem ω N)
    (QN : M.mem Q N) (TN : M.mem T N) (aN : M.mem a₀ N)
    (gset : Gset_d Q T Q D H)
    (accepted : ∀ i p, Rd_entry_d i p f → M.mem p N ∧ M.mem p H)
    (inhull : ∃ p, M.mem p N ∧ M.mem p H)
    (directed : ∀ p q, M.mem p N → M.mem q N → M.mem p H → M.mem q H →
      ∃ r, M.mem r N ∧ M.mem r H ∧ Entry_d M r p T ∧ Entry_d M r q T)
    (hits : ∀ D, M.mem D N → Dense_set_d M Q T Q D → ∃ p, M.mem p N ∧ M.mem p H ∧ M.mem p D)
    (fe : Fn0_d ω N e) (ff : Fn0_d ω Q f) (fu : Fn0_d ω ω u)
    (fv : Fn0_d ω ω v) (fw : Fn0_d ω ω w)
    (run : Nr_at_d ω X Q T ω e f x u v w)
    {φ : Formula 1 7} (hc : φ.FreeClosed)
    (root : S3_at_d φ X Q T ω a₀ ω e f v w) :
    RootedShellWitness φ N Q T ω a₀ x := by
  obtain ⟨B,F,j,cB,RB,tb,iso,_,back,dst,emb⟩ := selem_collapse_l Z hw tr src model elem
  obtain ⟨Q',_,qF⟩ := iso.function.2.1 Q QN
  obtain ⟨T',_,tF⟩ := iso.function.2.1 T TN
  obtain ⟨a₀',_,aF⟩ := iso.function.2.1 a₀ aN
  obtain ⟨H',filt,imageH⟩ := collapse_global_filter_l Z hw src tr dst tb iso back emb model.subset qF tF
    gset inhull directed hits
  obtain ⟨b,τ,p,b',τ',p',bb,ττ,pp,bQ,pQ,pH',pb',signed,named,rows⟩ :=
    collapse_positive_matrix Z hw src tr dst tb iso back emb model.subset allNat ωN qF tF aF imageH
      fe ff fu fv fw (fun i p h=>(accepted i p h).1) (fun i p h=>(accepted i p h).2) run φ hc root
  have bQ' := (iso.member b Q b' Q' bb qF).mp bQ
  have bH' := filt.upward p' b' pH' bQ' pb'
  exact ⟨B,F,Q',T',a₀',H',b',τ',p',tb,iso,qF,tF,collapse_omega_l Z hw tb iso allNat ωN,aF,
    filt,bH',pH',(iso.function.bound_l ττ).2,signed,named,rows⟩

set_option maxHeartbeats 1500000 in
theorem rooted_signed_branch_witness_l {ω c X R u S L T E K Wₛ D J Ys ds hs Fs As
    Q V Zg Yg dg hg lg rg Fg Ag C ZZ W Y a b c' d' l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa q' : M.Domain}
    {φ : Formula 1 7} (hc : φ.FreeClosed) (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (O : Cond_order_d M Q V Q)
    (sh : Sh_tree_d Z ω c X R u S L T E K Wₛ D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg ZZ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z φ link.tree a₀ Aa)
    (params : Jt_params_d ω X Q V C)
    (ωC : ∃ i, Rd_entry_d i ω C)
    (aC : ∃ i, Rd_entry_d i a₀ C)
    (natC : ∀ n, M.mem n ω → ∃ i, Rd_entry_d i n C)
    (fq' : M.IsSetFunctionFromTo I q' ω Yn) (branch' : Branch_d Fn Aa q') :
    ∃ N x, M.CardinalLessOrEqual I N ω ∧ Fc_closed_d I ω T K N ∧
      Fn0_d ω ω x ∧ (∃ h t z q un vn wn, Nr_cols_d Z an bn cn dn ln rn dx dh q' x h t z q un vn wn) ∧
      RootedShellWitness φ N Q V ω a₀ x := by
  obtain ⟨N,cN,RN,D,H,x,e,f,un,vn,wn,model,elem,count,closed,fx,fe,ff,fu,fv,fw,cols,run,root,constants,
      filt,accepted,inhull,directed,hits⟩ :=
    signed_branch_hull_l Z hw O sh gn joint link signed params fq' branch'
  have ωN : M.mem ω N := ωC.elim fun i h => constants i ω h
  have aN : M.mem a₀ N := aC.elim fun i h => constants i a₀ h
  have QN : M.mem Q N := params.conditions.elim fun i h => constants i Q h
  have VN : M.mem V N := params.order.elim fun i h => constants i V h
  have allNat : M.MemberSubset ω N := fun n hn => (natC n hn).elim fun i h => constants i n h
  obtain ⟨h,t,z,q,cols⟩ := cols
  exact ⟨N,x,count,closed,fx,⟨h,t,z,q,un,vn,wn,cols⟩,
    rooted_hull_witness_l Z hw src tr model elem allNat ωN QN VN aN filt accepted inhull directed hits
      fe ff fu fv fw run hc root⟩

#print axioms rooted_hull_witness_l
#print axioms rooted_signed_branch_witness_l
end UltimateL.HODSeat.UBScaleSource
