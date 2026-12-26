import ColumnZhuInverseInaccessible
import ColumnCheckAnchor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {V:Structure.{0}}(CV:V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CV
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

/-- Actual cofinal inaccessibles of the inverse choice model,
provided by the original proper-class large-cardinal trace and the
actual common generic extension. No AD+ assertion implies this
without the given strong ambient source. -/
theorem zhu_inverse_cofinal_inacc {w P L:V.Domain}
    (hw:V.IsOmega w)(O:Cond_order_d V P L P)
    {G:V.Domain→Prop}(gen:Generic_d V P L P G)
    (k:FullMap V (extension_l V Z P L P G))
    (kg:∀a,Gval_d V P L P G a (k.map a))
    (larg:∀a,V.IsOrdinal a→∃m,V.mem a m∧V.IsRegularCardinal I m∧V.IsStrongLimitCardinal I m)
    {N:Structure.{0}}(CN:N.Models ZFC)
    (e:FullMap N (extension_l V Z P L P G))
    (all:∀a,(extension_l V Z P L P G).IsOrdinal a→∃b,e.map b=a):
    ∀δ,N.IsOrdinal δ→∃m,N.mem δ m∧N.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) m∧
      N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) m:=by
  let E:=extension_l V Z P L P G
  let ZE:=preserves_zf_l O Z gen
  let W:=ZFC.models_zf_l CN
  let J:=kp_pair_l (ZF.modelsKP W)
  let K:=kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨h,hc,hf,hi,ord⟩:=check_map_ordinals_l O Z gen bg
  have hh:∀a,h a=k.map a:=fun a=>(gval_check_map_l O Z gen bg h hc a (k.map a)).mp (kg a)
  obtain ⟨μ,F,om,fn,onto⟩:=ZFC.ordinal_enum_l CV I P
  have small:=ZFC.surjection_bound_l I CV fn onto
  intro δ od
  have de:E.IsOrdinal (e.map δ):=(KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP ZE) e.map e.inj e.full).mp od
  obtain ⟨α,oa,ae⟩:=(ord (e.map δ)).mp de
  have both (x y:V.Domain)(ox:V.IsOrdinal x)(oy:V.IsOrdinal y):
      ∃m,V.mem x m∧V.mem y m∧V.IsRegularCardinal I m∧V.IsStrongLimitCardinal I m:=by
    rcases ox.trichotomy Z.1 oy (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) x y) with h|h|h
    · obtain ⟨m,xm,r,s⟩:=larg x ox
      exact ⟨m,xm,(Z.1.eq_of_same_members x y h) ▸ xm,r,s⟩
    · obtain ⟨m,ym,r,s⟩:=larg y oy
      exact ⟨m,r.isCardinal.1.transitive y ym x h,ym,r,s⟩
    · obtain ⟨m,xm,r,s⟩:=larg x ox
      exact ⟨m,xm,r.isCardinal.1.transitive x xm y h,r,s⟩
  obtain ⟨m0,am,μm,r0,_⟩:=both α μ oa om
  obtain ⟨m,m0m,wm,reg,str⟩:=both m0 w r0.isCardinal.1 (hw.isOrdinal (ZF.modelsKP Z))
  have am':V.mem α m:=reg.isCardinal.1.transitive m0 m0m α am
  have μm':V.mem μ m:=reg.isCardinal.1.transitive m0 m0m μ μm
  obtain ⟨rE,sE⟩:=small_inaccessible_l CV hw wm small μm' reg str O gen bg h hi hf hc
  obtain ⟨mW,me⟩:=all _ rE.isCardinal.1
  have ae':k.map α=e.map δ:=(hh α).symm.trans ae
  have me':k.map m=e.map mW:=(hh m).symm.trans me.symm
  have above:E.mem (e.map δ) (e.map mW):=ae' ▸ me' ▸ k.mem.mpr am'
  exact ⟨mW,zhu_inverse_inaccessible_down CN ZE e (me.symm ▸ rE) (me.symm ▸ sE) above⟩

#print axioms zhu_inverse_cofinal_inacc
end UltimateL.RouteCol
