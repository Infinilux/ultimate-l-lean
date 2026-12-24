import UBScaleGoodShTree
import UBScaleRegisteredRun
import UBScaleS3RootTree
import YesMetaZFC.Model.Forcing.Order.NameComplete
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 2000000 in
theorem good_signed_branch_hull_l {ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As
    Q V Zg Yg dg hg lg rg Fg Ag C ZZ W Y a b c' d' l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa q' : M.Domain}
    {φ : Formula 1 7} (hw : M.IsOmega ω)
    (O : Cond_order_d M Q V Q)
    (sh : GoodSh_tree_d Z ω c X R u S L T E K fgood Tgood Egood Kgood Wₛ D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg ZZ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z φ link.tree a₀ Aa)
    (params : Jt_params_d ω X Q V C)
    (fq' : M.IsSetFunctionFromTo I q' ω Yn) (branch' : Branch_d Fn Aa q') :
    ∃ N cN RN D H x e f un vn wn,
      Ssub_d I c cN X R N RN ∧ Selem_d I ω c cN ∧
      M.CardinalLessOrEqual I N ω ∧ Fc_closed_d I ω T K N ∧ Fs_closed_d I ω fgood N ∧
      Fn0_d ω ω x ∧ Fn0_d ω N e ∧ Fn0_d ω Q f ∧
      Fn0_d ω ω un ∧ Fn0_d ω ω vn ∧ Fn0_d ω ω wn ∧
      (∃ h t z q, Nr_cols_d Z an bn cn dn ln rn dx dh q' x h t z q un vn wn) ∧
      Nr_at_d ω X Q V ω e f x un vn wn ∧ S3_at_d φ X Q V ω a₀ ω e f vn wn ∧
      (∀ i x, Rd_entry_d i x C → M.mem x N) ∧
      Gset_d Q V Q D H ∧
      (∀ i p, Rd_entry_d i p f → M.mem p N ∧ M.mem p H) ∧
      (∃ p, M.mem p N ∧ M.mem p H) ∧
      (∀ p q, M.mem p N → M.mem q N → M.mem p H → M.mem q H →
        ∃ r, M.mem r N ∧ M.mem r H ∧ Entry_d M r p V ∧ Entry_d M r q V) ∧
      (∀ D, M.mem D N → Dense_set_d M Q V Q D → ∃ p, M.mem p N ∧ M.mem p H ∧ M.mem p D) := by
  have oldBranch : Branch_d Fn An q' :=
    fun q hq sub => ((signed.nodes q).mp (branch' q hq sub)).1
  obtain ⟨x,h',t',z',q,u',v',w',e,f,cols',fx,fq,fu,fv,fw,fe,ff,branch,qe,qf,run⟩ :=
    link.tree.decode_l Z hw fq' oldBranch
  have signedRun := ((signed.branch_l Z hw fq' cols' qe qf).mp branch').2
  obtain ⟨t,z,s,p,v,w,e₀,g,f₀,cols,fs,fp,fe₀,ff₀,frv,frw,bs,bp,se,pe,pg,gf,registered,constants⟩ :=
    joint.decode_l Z hw fq branch
  obtain ⟨qee,qff⟩ := link.projections.compatible_l Z cols se pg gf
  have eqe := qee.unique_l I Z.1 qe
  subst e₀
  have eqf := qff.unique_l I Z.1 qf
  subst f₀
  obtain ⟨N,cN,RN,e₀,model,elem,count,feN,range,se₀,closed,good⟩ := sh.elementary_l Z hw fs bs
  have eq := se₀.unique_l I Z.1 se
  subst e₀
  obtain ⟨ea,ga,fa,ua,_,_,fua,pea,pga,gfa,_,gnRun⟩ := gn.run_l Z hw fp bp
  have eq := pea.unique_l I Z.1 pe
  subst ea
  have eq := pga.unique_l I Z.1 pg
  subst ga
  have eq := gfa.unique_l I Z.1 gf
  subst fa
  have fc := constants.range_l feN params.function frw
  obtain ⟨D,H,filt,accepted,inhabited,directed,hits⟩ := registered_global_run Z hw O fe₀ range ff₀ fua frv gnRun registered
  exact ⟨N,cN,RN,D,H,x,e,f,u',v',w',model,elem,count,closed,good,fx,feN,ff₀,fu,fv,fw,
    ⟨h',t',z',q,cols'⟩,run,signedRun,(fun i x ix => (fc.bound_l ix).2),filt,accepted,inhabited,directed,hits⟩

#print axioms good_signed_branch_hull_l
end UltimateL.HODSeat.UBScaleSource
