import ColumnZhuInverseCofinalInacc
import ColumnCheckAnchor
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Extension.Generic
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N V:Structure.{0}} (ZN:N.Models ZF) (CV:V.Models ZFC) (j:FullMap N V)
local_alias "Z"=>ZFC.models_zf_l CV
local_alias "I"=>kp_pair_l (ZF.modelsKP ZN)
local_alias "J"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000

/-- Choose the relative-generator forcing as the restriction of one
genuine original ambient generic. This gives an actual full-member
map of the inner quotient into the ambient extension, even without
Choice in the old determinacy model. -/
theorem zhu_actual_outer_inner_envelope {P Q b p₀:N.Domain}
    (O:Cond_order_d N P Q P) (hp:N.mem p₀ P) (ne:p₀≠P)
    (cnt:∃ l:Nat→V.Domain,Function.Surjective l)
    (topb:N.mem b P) (top:∀ q,N.mem q P→Entry_d N q b Q):
    ∃ G:V.Domain→Prop, ∃ _gen:Generic_d V (j.map P) (j.map Q) (j.map P) G,
      G (j.map p₀)∧G (j.map b)∧
      ∃ _g:Generic_d N P Q P (G ∘ j.map),
      ∃ k:FullMap V (extension_l V Z (j.map P) (j.map Q) (j.map P) G),
      ∃ i:FullMap (extension_l N ZN P Q P (G ∘ j.map)) (extension_l V Z (j.map P) (j.map Q) (j.map P) G),
        (∀ a,Gval_d V (j.map P) (j.map Q) (j.map P) G a (k.map a))∧
        (∀ a y,Gval_d N P Q P (G ∘ j.map) a y→i.map y=k.map (j.map a)) := by
  dsimp only
  let OV:=image_cond_order_l (ZF.modelsKP ZN) Z.1 j.map j.inj j.full O
  obtain ⟨l,onto⟩:=cnt
  obtain ⟨G,gen,pG⟩:=internal_generic_l OV l onto (j.mem.mpr hp) (fun h=>ne (j.inj h))
  have bG:G (j.map b):=gen.upward _ _ pG (j.mem.mpr topb)
    ((image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZN)) Z.1 p₀ b Q).mp (top p₀ hp))
  let E:=extension_l V Z (j.map P) (j.map Q) (j.map P) G
  let ZE:=preserves_zf_l OV Z gen
  obtain ⟨k,ck,kf,ki⟩:=check_map_l OV Z gen bG
  let K:FullMap V E:=⟨k,ki,kf⟩
  have ground a:=(gval_check_map_l OV Z gen bG k ck a (k a)).mpr rfl
  obtain ⟨H,members,_⟩:=gen.value_set_l Z OV k ground
  let ej:=j.composed K
  have sub:E.MemberSubset H (ej.map P):=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=(members x).mp hx
    exact K.mem.mpr (gen.proper q hq).1
  have gg:=Generic_d.ground_pull_l (ZF.modelsKP ZN) Z.1 j.map j.inj j.full gen
  have law q:E.mem (ej.map q) H↔G (j.map q):=⟨fun h=>by
    obtain ⟨a,ag,eq⟩:=(members _).mp h
    exact ki eq ▸ ag,fun h=>(members _).mpr ⟨j.map q,h,rfl⟩⟩
  have eq:(fun q:N.Domain=>E.mem (ej.map q) H)=G ∘ j.map:=funext fun q=>propext (law q)
  have actual:Generic_d N P Q P (fun q=>E.mem (ej.map q) H):=eq.symm ▸ gg
  obtain ⟨r,rlaw⟩:=actual_generic_full_map ZN ZE ej O sub actual
  have align a y (ay:Gval_d N P Q P (fun q=>E.mem (ej.map q) H) a y):r.map y=ej.map a:=by
    obtain ⟨c,t,hc,ct,ty⟩:=ay
    exact checked_name_matches_ground_anchor ZE ZN ej O sub actual hc r rlaw ct ty
  have pack:∃ i:FullMap (extension_l N ZN P Q P (fun q=>E.mem (ej.map q) H)) E,
      ∀ a y,Gval_d N P Q P (fun q=>E.mem (ej.map q) H) a y→i.map y=ej.map a := ⟨r,align⟩
  have pack':∃ i:FullMap (extension_l N ZN P Q P (G ∘ j.map)) E,
      ∀ a y,Gval_d N P Q P (G ∘ j.map) a y→i.map y=ej.map a := eq ▸ pack
  obtain ⟨i,read⟩:=pack'
  exact ⟨G,gen,pG,bG,gg,K,i,ground,read⟩

#print axioms zhu_actual_outer_inner_envelope
end UltimateL.RouteCol
