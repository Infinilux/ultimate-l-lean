import UBDerivedFixedGenericAbsorption
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
set_option maxHeartbeats 2000000

include ZW ZE in
/-- A dense push between actual ground posets realizes the target
generic filter as an ambient set, with exactly the same full
extension image (not merely an abstract isomorphism). -/
theorem vp_actual_dense_push_both (j : FullMap W E)
    {P R z Q S w F a : W.Domain} {H : W.Domain→Prop}
    (O : Cond_order_d W P R z) (L : Cond_order_d W Q S w)
    (map : Dmap_d P R z Q S w F)
    (ha : W.mem a Q) (top : ∀q,W.mem q Q→Entry_d W q a S)
    (gen : Generic_d W P R z H)
    (r : FullMap (extension_l W ZW P R z H) E)
    (ground : ∀ a y,Gval_d W P R z H a y→r.map y=j.map a) :
    ∃ G,E.MemberSubset G (j.map Q)∧
      (∀ q,E.mem (j.map q) G ↔ Push_generic_d Q S F H q)∧
      ∃ (_ : Generic_d W Q S w (fun q=>E.mem (j.map q) G)),
        ∃ s : FullMap (extension_l W ZW Q S w (fun q=>E.mem (j.map q) G)) E,
          (∀ a y,Gval_d W Q S w (fun q=>E.mem (j.map q) G) a y→s.map y=j.map a)∧
          (∀ x : (extension_l W ZW P R z H).Domain,∃ y,s.map y=r.map x)∧
          ∀ y : (extension_l W ZW Q S w (fun q=>E.mem (j.map q) G)).Domain,∃ x,r.map x=s.map y := by
  -- Keep the existing public parameter for compatibility.
  have _ := ZE
  obtain ⟨g,iso⟩ := map.push_extension_l ZW O L ha top gen
  let A := extension_l W ZW P R z H
  let K := Push_generic_d Q S F H
  let B := extension_l W ZW Q S w K
  obtain ⟨f,mem,fi,fs,fg⟩ := iso.symm_l
  have full a y : A.mem y (f a)↔∃ x,B.mem x a∧f x=y := by
    obtain ⟨x,rfl⟩ := fs y
    exact (mem x a).symm.trans ⟨fun h=>⟨x,h,rfl⟩,fun ⟨v,h,eq⟩=>fi eq ▸ h⟩
  let s : FullMap B E := ⟨r.map ∘ f,r.inj.comp fi,by
    intro a y
    constructor
    · intro h
      obtain ⟨v,va,rfl⟩ := (r.full (f a) y).mp h
      obtain ⟨x,xa,rfl⟩ := (full a v).mp va
      exact ⟨x,xa,rfl⟩
    · rintro ⟨x,xa,rfl⟩
      exact r.mem.mpr ((mem x a).mp xa)⟩
  have sground a y (h : Gval_d W Q S w K a y) : s.map y=j.map a := ground a (f y) ((fg a y).mp h)
  obtain ⟨b,bg⟩ := g.inhabited
  obtain ⟨k,checks,kfull,ki⟩ := check_map_l L ZW g bg
  have fixed a : s.map (k a)=j.map a :=
    sground a (k a) ((gval_check_map_l L ZW g bg k checks a (k a)).mpr rfl)
  obtain ⟨G₀,gr,_⟩ := g.value_set_l ZW L k (fun a=>(gval_check_map_l L ZW g bg k checks a (k a)).mpr rfl)
  let G := s.map G₀
  have read q : E.mem (j.map q) G↔K q := by
    rw [←fixed q]
    exact s.mem.trans ⟨fun h=>by
      obtain ⟨v,hv,eq⟩ := (gr (k q)).mp h
      exact ki eq ▸ hv,fun h=>(gr (k q)).mpr ⟨q,h,rfl⟩⟩
  have sub : E.MemberSubset G (j.map Q) := by
    intro x xG
    obtain ⟨v,vg,rfl⟩ := (s.full G₀ x).mp xG
    obtain ⟨q,qg,rfl⟩ := (gr v).mp vg
    exact (fixed q).symm ▸ j.mem.mpr (g.proper q qg).1
  refine ⟨G,sub,read,?_⟩
  have eq : (fun q=>E.mem (j.map q) G)=K := funext fun q=>propext (read q)
  rw [eq]
  exact ⟨g,s,sground,(fun x=>by
    obtain ⟨y,eq⟩ := fs x
    exact ⟨y,congrArg r.map eq⟩),fun y=>⟨f y,rfl⟩⟩

#print axioms vp_actual_dense_push_both
end UltimateL.HODSeat.RelativeDegree.Vopenka
