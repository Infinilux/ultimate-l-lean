import UBScaleS3Image
import YesMetaZFC.Model.Forcing.Order.NameComplete
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1500000 in
/-- The actual converse native branch factory: same query real x,
same fixed name and root condition; genuine registered generic run
and complete digit witnesses feed the literal ground S3 tree. -/
theorem signed_branch_from_run_l {ω X N Q V C
    Ys Yg Zg Fs As Fg Ag ds dg hg lg rg Zg₀ W Y a b c d l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa
    e f ug vg x β τ p s : M.Domain}
    {φ : Formula 1 7} (hw : M.IsOmega ω)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg Zg₀ W Y a b c d l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z φ link.tree a₀ Aa)
    (params : Jt_params_d ω X Q V C)
    (sub : M.MemberSubset N X) (fnC : ∀ i y, Rd_entry_d i y C → M.mem y N)
    (fe : Fn0_d ω N e) (onto : M.IsSetSurjectiveOnto I e ω N)
    (ff : Fn0_d ω Q f) (fu : Fn0_d ω ω ug) (fv : Fn0_d ω ω vg)
    (reg : Rg_d e f vg) (gnRun : Gn_at_d Q V ω e f ug)
    (shword : M.IsSetFunctionFromTo I s ω Ys) (shbranch : Branch_d Fs As s)
    (shread : Fseq_recode_d I ds s e)
    (fx : Fn0_d ω ω x) (βN : M.mem β N) (τN : M.mem τ N)
    (base : M.mem β Q ∧ Rd_entry_d p β V ∧ Nr_base_d X Q V ω β τ p)
    (root : S3_check_d φ X Q V ω a₀ β τ p)
    (zero : ∀ o, (∀ y, ¬ M.mem y o) → Rd_entry_d o p f)
    (total : ∀ i, M.mem i ω → ∃ k, M.mem k ω ∧ Nr_hit_d X Q V β τ x f i k) :
    ∃ q, M.IsSetFunctionFromTo I q ω Yn ∧ Branch_d Fn Aa q ∧ Fseq_recode_d I dx q x := by
  obtain ⟨pword,gword,fp,bp,pe,pg,gf,gu⟩ := gn.of_run_l Z (fe.mono_target_l sub) ff fu gnRun
  have fc := params.function.retarget_l fnC
  obtain ⟨wreg,fwreg,regC⟩ := rg_lift_l Z hw fe onto fc
  obtain ⟨q,t,z,fq,bq,cols⟩ := joint.of_data_l Z shword shbranch fp bp fv fwreg shread pe pg gf reg regC
  obtain ⟨qe,qf⟩ := link.projections.compatible_l Z cols shread pg gf
  obtain ⟨u,v,w,un,vn,wn,nrRun,selectB,selectT⟩ := nr_run_l Z hw fe onto ff fx βN τN base zero total
  have signRun : S3_at_d φ X Q V ω a₀ ω e f v w := by
    intro o i j p' β' τ' ho hi hj empty oi oj ib jt op
    have be := selectB o i β' oi ib
    have te := selectT o j τ' oj jt
    have pe := (fn0_function_l (ZF.modelsKP Z) ff).1.2 _ _ _ op (zero o empty)
    exact be.symm ▸ te.symm ▸ pe.symm ▸ root
  obtain ⟨q',h',t',z',fq',branch',cols'⟩ := link.tree.of_data_l Z fx
    (fn0_of_function_l (ZF.modelsKP Z) fq) un vn wn bq qe qf nrRun
  exact ⟨q',fq',((signed.branch_l Z hw fq' cols' qe qf).mpr ⟨branch',signRun⟩),cols'.query⟩

#print axioms signed_branch_from_run_l
end UltimateL.HODSeat.UBScaleSource
