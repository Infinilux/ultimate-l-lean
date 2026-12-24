import UBScaleImageDigitRoot
import UBScaleGenericBranchComplete
import UBScaleGoodShImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
variable {Q Qr D U a₀ a b : M.Domain} (O : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T) (uT : M.mem U T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
    (product : M.IsCartesianProduct I D w w)
    (pool : ∀ τ, M.mem τ U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b D τ)
variable {G : M.Domain → Prop} (gen : Generic_d M Q Qr Q G) (gb : G b)
local_alias "E" => extension_l M Z Q Qr Q G
local_alias "CE" => preserves_zfc_l O C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)
variable (e : CheckedMap M E)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a))
    {x : E.Domain} (real : Fn0_d (e.map w) (e.map w) x)
set_option maxHeartbeats 1800000 in
include C h hw transT O qT qrT wT uT aP aσ product pool gen gb e ec real in
/-- The full arbitrary actual small-generic-extension converse:
the true sign of any new real x has a branch on the literal image
of the ORIGINAL S3 tree. No change of alphabet, source shell, sign,
or real; all new name/condition/hull data are constructed. -/
theorem image_signed_branch_complete_l
    {u₀ C₀ L T₀ E₀ K₀ fgood Tgood Egood Kgood Wₛ Ds J Ys ds hs Fs As
      Zg Yg dg hg lg rg Fg Ag Cparam ZZ W Y a' b' c' d' l r F A
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aa : M.Domain}
    (sign : Bool)
    (sh : GoodSh_tree_d Z w c P R u₀ C₀ L T₀ E₀ K₀ fgood Tgood Egood Kgood Wₛ Ds J Ys ds hs Fs As)
    (countGood : M.CardinalLessOrEqual I Tgood w)
    (gn : Gn_tree_d Z w P Q Qr Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z w P Q Cparam Ys Yg Zg Fs As Fg Ag ds dg hg lg ZZ W Y a' b' c' d' l r F A)
    (link : Nr_link_d Z joint Qr de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z (signedQueryForce_m φ sign) link.tree a₀ Aa)
    (params : Jt_params_d w P Q Qr Cparam)
    (answer : if sign then Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ) :
    ∃ q, E.IsSetFunctionFromTo IE q (e.map w) (e.map Yn) ∧ Branch_d (e.map Fn) (e.map Aa) q ∧
      Fseq_recode_d IE (e.map dx) q x := by
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have space := image_fseq_l Z ZE e.map e.inj e.full hw hw' sh.skolem.params
  have opD := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full sh.aug_domain
  have opK := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full sh.aug_graph
  obtain ⟨ι,inj⟩ := countGood
  have opCount : E.CardinalLessOrEqual IE (e.map Tgood) (e.map w) :=
    ⟨e.map ι,image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full inj⟩
  have gn' := image_gn_tree_l e.map e.inj e.full Z ZE hw hw' gn
  have joint' := image_jt_tree_l Z ZE e.map e.inj e.full hw hw' joint
  have link' := image_nr_link_l Z ZE e.map e.inj e.full hw hw' joint link
  have signed' := image_s3_tree_l Z ZE e.map e.inj e.full (signedQueryForce_closed φ hc sign) hw hw' signed
  have params' := image_jt_params_l Z ZE e.map e.inj e.full params
  obtain ⟨H,τ,p,βX,τX,pX,pH,proper,step,base,root,digit,strong⟩ :=
    image_generic_root_digits_l C h transT O qT qrT wT uT aP aσ product pool gen gb e ec real hw sign answer
  exact generic_branch_complete_l CE hw' space opD opK opCount gn' joint' link' signed' params'
    (fun sub closed fe onto => sh.image_closed_branch Z ZE e.map e.inj e.full hw hw' sub closed fe onto)
    βX τX pX pH proper step real base root digit strong

#print axioms image_signed_branch_complete_l
end UltimateL.HODSeat.UBScaleSource
