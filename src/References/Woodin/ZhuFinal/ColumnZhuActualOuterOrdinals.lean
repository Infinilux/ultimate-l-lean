import ColumnZhuActualOuterEnvelope
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N V:Structure.{0}}(ZN:N.Models ZF)(CV:V.Models ZFC)(j:FullMap N V)
local_alias "Z" => ZFC.models_zf_l CV
set_option maxHeartbeats 4500000

/-- The actual inner forcing envelope has ALL ordinals precisely
when the original N and V shared them. The proof is actual checked
ordinal coverage on both forcings, not a presumption about ranks. -/
theorem zhu_actual_outer_ordinals {P Q:N.Domain}
    (O:Cond_order_d N P Q P)
    (all:∀x,V.IsOrdinal x→∃y,j.map y=x)
    {G:V.Domain→Prop}(gen:Generic_d V (j.map P) (j.map Q) (j.map P) G)
    (g:Generic_d N P Q P (G ∘ j.map))
    (k:FullMap V (extension_l V Z (j.map P) (j.map Q) (j.map P) G))
    (i:FullMap (extension_l N ZN P Q P (G ∘ j.map)) (extension_l V Z (j.map P) (j.map Q) (j.map P) G))
    (kg:∀a,Gval_d V (j.map P) (j.map Q) (j.map P) G a (k.map a))
    (ig:∀a y,Gval_d N P Q P (G ∘ j.map) a y→i.map y=k.map (j.map a)):
    ∀x,(extension_l V Z (j.map P) (j.map Q) (j.map P) G).IsOrdinal x→
      ∃y,(extension_l N ZN P Q P (G ∘ j.map)).IsOrdinal y∧i.map y=x:=by
  let OV:=image_cond_order_l (ZF.modelsKP ZN) Z.1 j.map j.inj j.full O
  let W:=extension_l N ZN P Q P (G ∘ j.map)
  let WE:=extension_l V Z (j.map P) (j.map Q) (j.map P) G
  let ZW:=preserves_zf_l O ZN g
  obtain ⟨p,pg⟩:=gen.inhabited
  obtain ⟨h,hc,_,_,ord⟩:=check_map_ordinals_l OV Z gen pg
  intro x ox
  obtain ⟨a,oa,ax⟩:=(ord x).mp ox
  have ke:k.map a=x:=((gval_check_map_l OV Z gen pg h hc a (k.map a)).mp (kg a)).symm.trans ax
  obtain ⟨b,be⟩:=all a oa
  have ob:N.IsOrdinal b:=(KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP Z) j.map j.inj j.full).mpr (be.symm ▸ oa)
  obtain ⟨e,eg,_⟩:=zhu_actual_checked_map ZN O g
  have oe:W.IsOrdinal (e.map b):=(KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZW) e.map e.inj e.full).mp ob
  exact ⟨e.map b,oe,(ig b _ (eg b)).trans (be.symm ▸ ke)⟩

#print axioms zhu_actual_outer_ordinals
end UltimateL.RouteCol
