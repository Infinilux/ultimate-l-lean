import UltimateL_WoodinGHCountableOrdinalNorm
import UltimateL_WoodinGHNameSupport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000
theorem zhu_literal_hc_name_unique {w R z f g b x y:M.Domain}
    (real:Baire_d J w R) (ze:∀ t,¬M.mem t z) (zw:M.mem z w)
    (idx:Kc_index_d J w f g)
    (xn:Kh_name_d w z f g b x) (yn:Kh_name_d w z f g b y) : x=y := by
  obtain ⟨D,T,F,xc⟩:=xn
  obtain ⟨D',T',F',yc⟩:=yn
  have re u (h:Fn0_d w w u):M.mem u R:=(real.2 u).mpr (fn0_function_l K h)
  have eq:Rt_truth_d z R kc_eq_t (fun i=>[f,g,b,b].get i):=
    (kc_eq_truth_l Z real.1 idx ze zw re xc xc).mpr rfl
  exact (kc_eq_truth_l Z real.1 idx ze zw re xc yc).mp eq

theorem zhu_realized_hc_name {w R z f g a:M.Domain}
    (real:Baire_d J w R) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (hc:Kh_counted_d w a) : ∃ b,M.mem b R∧Kh_name_d w z f g b a := by
  obtain ⟨T,h,cover⟩:=hc
  obtain ⟨b,D,F,binary,iso⟩:=kc_object_encode_l Z real.1 zw idx cover
  exact ⟨b,(real.2 b).mpr (fn0_function_l K binary.1),D,T,F,iso⟩

include Z in
theorem zhu_hc_pair {w a b p:M.Domain} (hw:M.IsOmega w)
    (ah:Kh_counted_d w a) (bh:Kh_counted_d w b) (pair:KPair_d M p a b):
    Kh_counted_d w p := by
  obtain ⟨A,e,atr,aa,ef,ei⟩:=ah
  obtain ⟨B,h,btr,bb,hf,hi⟩:=bh
  have ac:M.CardinalLessOrEqual J A w:=⟨e,fn0_function_l K ef,
    fun x y i xi yi=>ei x (ef.bound_l xi).1 y (ef.bound_l yi).1 i (ef.bound_l xi).2 xi yi⟩
  have bc:M.CardinalLessOrEqual J B w:=⟨h,fn0_function_l K hf,
    fun x y i xi yi=>hi x (hf.bound_l xi).1 y (hf.bound_l yi).1 i (hf.bound_l xi).2 xi yi⟩
  obtain ⟨V,vu⟩:=KP.exists_unionOfTwo K A B
  have vt:M.TransitiveSet V:=fun x xv y yx=>(vu y).mpr (((vu x).mp xv).elim
    (fun xa=>.inl (atr x xa y yx)) (fun xb=>.inr (btr x xb y yx)))
  obtain ⟨D,dt,dc,_,pairs⟩:=countable_pair_enclosure Z hw vt
    (ZF.countable_union_two_l J Z hw ac bc vu)
  obtain ⟨f,fi⟩:=dc
  exact ⟨D,f,dt,pairs p a b ((vu a).mpr (.inl aa)) ((vu b).mpr (.inr bb)) pair,
    fn0_of_function_l K fi.1,fun x _ y _ r _ xr yr=>fi.2 x y r xr yr⟩

theorem zhu_counted_real_marker_enclosure {w R H : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset H R) (count : M.CardinalLessOrEqual J H w) :
    ∃B,M.TransitiveSet B∧M.CardinalLessOrEqual J B w∧M.MemberSubset H B∧
      (∀r,M.mem r R→M.MemberSubset r B) := by
  let hw:=real.1
  have wc:M.CardinalLessOrEqual J w w:=ZF.exists_inclusionInjection Z J (fun _ h=>h)
  obtain ⟨C,ct,cc,_,pairs⟩:=countable_pair_enclosure Z hw (hw.transitive K) wc
  have rows x (xh:M.mem x R):M.MemberSubset x C:=by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩:=(fn0_of_function_l K ((real.2 x).mp xh)).1 p px
    exact pairs p i j iw jw pair
  obtain ⟨V,vr⟩:=KP.exists_unionOfTwo K C H
  have vt:M.TransitiveSet V:=fun x xv a ax=>(vr a).mpr (.inl
    (((vr x).mp xv).elim (fun xc=>ct x xc a ax) (fun xh=>rows x (sub x xh) a ax)))
  exact ⟨V,vt,ZF.countable_union_two_l J Z hw cc count vr,
    fun x xh=>(vr x).mpr (.inr xh),fun r rr x xr=>(vr x).mpr (.inl (rows r rr x xr))⟩
#print axioms zhu_literal_hc_name_unique
#print axioms zhu_realized_hc_name
#print axioms zhu_hc_pair
#print axioms zhu_counted_real_marker_enclosure
end UltimateL.RouteCol
