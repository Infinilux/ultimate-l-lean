import UltimateL_WoodinGHStepSeed
import UltimateL_WoodinGHStepSeedGrowth

/-! A factor which covers the chosen point computes exactly the original trace. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (src : GhHullMap Z w N B C k) (back : GhHullMap Z w T Y N h)
  (cy : M.MemberSubset C Y)
  (comm : ∀ a d z, Rd_entry_d a d k → Rd_entry_d d z h → Rd_entry_d a z f)

include hw map src back comm in
set_option maxHeartbeats 2800000 in
theorem gh_step_seed_read (ts : Rd_entry_d t s h) (tr : GhStepTrace (M:=M) C f p s H) :
    GhStepTrace (M:=M) C k p t H := by
  obtain ⟨d,R,d',R',mn,mt,emb⟩ := back.2.2.2.2
  have ff := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have fk := (gh_echo_elem_inj Z (show GhEchoElem Z w C N k from src.2.2.2.2)).1
  intro A
  rw [tr A]
  constructor
  · rintro ⟨ac,sub,F,af,sf⟩
    obtain ⟨D,dn,ad⟩ := fk.2.2 A ac
    obtain ⟨F',_,df⟩ := emb.1.1.2.2 D dn
    obtain rfl := ff.1.2 A F F' af (comm A D F' ad df)
    exact ⟨ac,sub,D,ad,(emb.member_l J Z hw mn mt ts df).mpr sf⟩
  rintro ⟨ac,sub,D,ad,td⟩
  obtain ⟨F,_,df⟩ := emb.1.1.2.2 D (fk.output_mem_of_pairMember ad)
  exact ⟨ac,sub,F,comm A D F ad df,(emb.member_l J Z hw mn mt ts df).mp td⟩

include hw map src back cy comm in
set_option maxHeartbeats 4200000 in
theorem gh_step_seed_factor (ts : Rd_entry_d t s h) (seed : GhStepSeed Z C T f z p s H) :
    GhStepSeed Z C N k z p t H := by
  obtain ⟨p',⟨path,pc,_,pp,point,_,_,_⟩,sp,_,out,tr⟩ := seed
  obtain ⟨d,R,d',R',mn,mt,emb⟩ := back.2.2.2.2
  obtain ⟨c,S,c',S',mc,mn',localMap⟩ := src.2.2.2.2
  have ff := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨P,pn,pk⟩ := localMap.1.1.2.2 p pc
  obtain ⟨P',_,hp⟩ := emb.1.1.2.2 P pn
  obtain rfl := ff.1.2 p p' P' pp (comm p P P' pk hp)
  have tp := (emb.member_l J Z hw mn mt ts hp).mpr sp
  have fix a (ap : M.mem a p) : Rd_entry_d a a k := by
    have ac := map.1 p pc a ap
    obtain ⟨u,un,au⟩ := localMap.1.1.2.2 a ac
    obtain ⟨v,_,uv⟩ := emb.1.1.2.2 u un
    obtain rfl := ff.1.2 a a v (point a ap) (comm a u v au uv)
    exact emb.1.2 u a a uv (back.2.2.2.1 a (cy a ac)) ▸ au
  have outside a (ac : M.mem a C) (at' : Rd_entry_d a t k) := out a ac (comm a t s at' ts)
  have miss (ap : M.mem t p) := outside t (map.1 p pc t ap) (fix t ap)
  have sub : M.MemberSubset p P := fun a ap =>
    (localMap.member_l J Z hw mc mn' (fix a ap) pk).mp ap
  refine ⟨P,⟨path,pc,pn,pk,fix,sub,⟨t,tp,miss,outside⟩,?_⟩,tp,miss,outside,
    gh_step_seed_read Z hw map src back comm ts tr⟩
  intro A aa fixed e ec inj
  obtain ⟨a,ap,at'⟩ := gh_step_onto Z hw src back.1 pk aa fixed ec inj t tp
  exact outside a (map.1 p pc a ap) at'

#print axioms gh_step_seed_read
#print axioms gh_step_seed_factor
end UltimateL.Intro.RankMarker
