import UltimateL_Woodin44ODActualPoint
import UltimateL_Woodin44ODBadCondition

/-! One coherent coded ground table for the Vopěnka product:
the checks, both digit names and the parameter are in the very same HOD[p]. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF)
noncomputable abbrev GhCjH (p : N.Domain) := hb_model_l W p
abbrev ghCjWH (p : N.Domain) := ZFC.models_zf_l (hb_model_zfc_l W p)
def ghCjHodMap (p : N.Domain) : FullMap (GhCjH W p) N :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
    ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,m,eq⟩ => eq ▸ m⟩⟩

structure GhCjHodFrame (p v X I₀ : N.Domain) (hi : Hb_d p I₀) where
  carrier : (GhCjH W p).Domain
  omega : (GhCjH W p).Domain
  packet : (GhCjH W p).Domain
  carrier_eq : carrier.val=I₀
  omega_eq : omega.val=v
  packet_eq : packet.val=p
  S : (GhCjH W p).Domain
  J₂ : (GhCjH W p).Domain
  S₂ : (GhCjH W p).Domain
  edge : ∀ i j, Entry_d N i j S.val ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p i j
  source : Cond_order_d (GhCjH W p) carrier S carrier
  prod : Prod_d (ghCjWH W p) carrier S carrier S J₂ S₂
  order : Cond_order_d (GhCjH W p) J₂ S₂ J₂
  Y : (GhCjH W p).Domain
  D : (GhCjH W p).Domain
  digits : N.IsCartesianProduct (kp_pair_l (ZF.modelsKP W)) Y.val v v
  table : GhCjActualNameTable W p v X D.val
  top : (GhCjH W p).Domain
  topI : N.mem top.val I₀
  topCode : GhCjODMin W p X top.val
  base : (GhCjH W p).Domain
  basePair : KPair_d (GhCjH W p) base top top
  baseGood : (GhCjH W p).mem base J₂

include W
theorem gh_cj_frame_exists {p v X I₀ : N.Domain} (hi : Hb_d p I₀)
    (po : ∀ a, N.mem a p → N.IsOrdinal a)
    (loc : Baire_d (kp_pair_l (ZF.modelsKP W)) v X) (nz : ∃ x, N.mem x X)
    (codes : GhCjCodePool W p X I₀) : Nonempty (GhCjHodFrame W p v X I₀ hi) := by
  let V := ghCjWH W p
  let i := ghCjHodMap W p
  let carrier : (GhCjH W p).Domain := ⟨I₀,hi⟩
  let op : (GhCjH W p).Domain := ⟨p,(gh_cj_packet_ground W po).1⟩
  let ω₀ : (GhCjH W p).Domain := ⟨v,ha_ordinal_l W false p (loc.1.isOrdinal (ZF.modelsKP W))⟩
  obtain ⟨D,hd,tab,_⟩ := gh_cj_hod_name_table W loc hi codes
  obtain ⟨Y,yt⟩ := ZF.exists_cartesianProduct V (kp_pair_l (ZF.modelsKP V)) ω₀ ω₀
  have digits : N.IsCartesianProduct (kp_pair_l (ZF.modelsKP W)) Y.val v v :=
    image_product_l (hEM:=V.1) (hPM:=KP.exists_pair (ZF.modelsKP V)) (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
      i.map i.inj i.full yt
  obtain ⟨S,J₂,S₂,edge,ord,pr,O⟩ := gh_cj_hod_product_forcing W hi codes
  obtain ⟨a,ax⟩ := nz
  have ox := ob_of_od_l W p (gh_baire_od W loc)
  obtain ⟨t,ct⟩ := gh_cj_od_minimum W ox
  have ti : N.mem t I₀ := (codes t).mpr ⟨X,⟨ox,fun _ h => h,a,ax,ax⟩,ct⟩
  let top : (GhCjH W p).Domain := ⟨t,ha_trans_l hi ti⟩
  obtain ⟨b,bp⟩ := (kp_pair_l (ZF.modelsKP V)).total top top
  exact ⟨⟨carrier,ω₀,op,rfl,rfl,rfl,S,J₂,S₂,edge,ord,pr,O,Y,⟨D,hd⟩,digits,tab,top,ti,ct,b,bp,
    (pr.pair b).mpr ⟨top,ti,top,ti,bp⟩⟩⟩

theorem GhCjHodFrame.top_in {p v X I₀ : N.Domain} {hi : Hb_d p I₀} (F : GhCjHodFrame W p v X I₀ hi)
    (codes : GhCjCodePool W p X I₀) {B : N.Domain → Prop} (bf : GhCjFilt p I₀ W B) : B F.top.val := by
  obtain ⟨a,ab⟩ := bf.inhabited
  obtain ⟨D,cond,dc⟩ := (codes a).mp (bf.proper _ ab)
  exact bf.up a F.top.val ab F.topI ⟨D,X,dc,F.topCode,cond.2.1⟩

#print axioms gh_cj_frame_exists
end UltimateL.Intro.RankMarker
