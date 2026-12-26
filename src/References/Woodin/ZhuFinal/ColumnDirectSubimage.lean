import ColumnDirectHCFixed
import ColumnFactorOrdinalSections
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_subimage {U X Y Q h B L:M.Domain}
    (read:VpDirectRead U X Q h B) (sub:M.MemberSubset Y X)
    (refl:∀ f,M.mem f X→RelEq U f f)
    (law:∀f g,Rd_entry_d f g L↔M.mem f Y∧M.mem g Y∧RelLt U f g)
    (down:∀ f g,M.mem f X→M.mem g Y→RelLt U f g→∃t,M.mem t Y∧RelEq U f t):
    ∃T k,Wc_map_d Y L T k∧∀f b,Rd_entry_d f b k↔M.mem f Y∧VpDirectValue Q h f b := by
  obtainₛ T,tr:=⟪b∈B | ∃f∈Y,VpDirectValue(Q,h,f,b)⟫ using J
  have tin f b (fy:M.mem f Y) (fb:VpDirectValue Q h f b):M.mem b T:=
    (tr b).mpr ⟨(read.bounds f b fb).2,f,fy,fb⟩
  have onto b (bt:M.mem b T):∃f,M.mem f Y∧VpDirectValue Q h f b:=(tr b).mp bt |>.2
  have trans:M.TransitiveSet T:=by
    intro b bt a ab
    obtain ⟨g,gy,gb⟩:=onto b bt
    obtain ⟨f,fx,fa⟩:=read.onto a (read.trans b ((tr b).mp bt).1 a ab)
    obtain ⟨t,ty,ft⟩:=down f g fx gy ((read.mem_read f g a b fa gb).mpr ab)
    obtain ⟨c,_,tc⟩:=read.total t (sub t ty)
    have ac: a=c:=(read.eq_read f t a c fa tc).mp ft
    exact ac.symm ▸ tin t c ty tc
  obtainₛ (point) k,kf,kr:=⟪f∈Y ↦ b∈T | VpDirectValue(Q,h,f,b)⟫ using J
  case total =>
    intro f fy
    obtain ⟨b,_,fb⟩:=read.total f (sub f fy)
    exact ⟨b,fb⟩
  case unique =>
    intro f fy b c fb fc
    exact (read.eq_read f f b c fb fc).mp (refl f (sub f fy))
  have sur:∀b,M.mem b T→∃f,M.mem f Y∧Rd_entry_d f b k:=by
    intro b bt
    obtain ⟨f,fy,fb⟩:=onto b bt
    exact ⟨f,fy,(kr f b).mpr ⟨fy,fb⟩⟩
  refine ⟨T,k,⟨trans,fn0_of_function_l K kf,sur,?_⟩,kr⟩
  intro f fy a at' fa b bt
  constructor
  · intro ba
    obtain ⟨g,gy,gb⟩:=sur b bt
    exact ⟨g,gy,(law g f).mpr ⟨gy,fy,(read.mem_read g f b a ((kr g b).mp gb).2 ((kr f a).mp fa).2).mpr ba⟩,gb⟩
  · rintro ⟨g,gy,gf,gb⟩
    exact (read.mem_read g f b a ((kr g b).mp gb).2 ((kr f a).mp fa).2).mp ((law g f).mp gf).2.2

include Z in
theorem vp_direct_subimage_stable {U X X' Y Q Q' h h' B B':M.Domain}
    (r:VpDirectRead U X Q h B) (s:VpDirectRead U X' Q' h' B')
    (sub:M.MemberSubset Y X) (sub':M.MemberSubset Y X')
     (down:∀ f g,M.mem f X→M.mem g Y→RelLt U f g→∃t,M.mem t Y∧RelEq U f t)
    (down':∀ f g,M.mem f X'→M.mem g Y→RelLt U f g→∃t,M.mem t Y∧RelEq U f t):
    ∀f a b,M.mem f Y→VpDirectValue Q h f a→VpDirectValue Q' h' f b→a=b := by
  obtainₛ L,_rel,law:=⟪f,g∈Y | RelLt(U,f,g)⟫ using J
  have reflX f (fx:M.mem f X):RelEq U f f:=by
    obtain ⟨a,_,fa⟩:=r.total f fx
    exact (r.eq_read f f a a fa fa).mpr rfl
  have reflX' f (fx:M.mem f X'):RelEq U f f:=by
    obtain ⟨a,_,fa⟩:=s.total f fx
    exact (s.eq_read f f a a fa fa).mpr rfl
  obtain ⟨T,k,kr,ke⟩:=vp_direct_subimage Z r sub reflX law down
  obtain ⟨T',k',kr',ke'⟩:=vp_direct_subimage Z s sub' reflX' law down'
  have eq:=kr.graph_unique_l Z kr'
  intro f a b fy fa fb
  exact (fn0_function_l K kr.function).1.2 f a b ((ke f a).mpr ⟨fy,fa⟩)
    (eq.symm ▸ (ke' f b).mpr ⟨fy,fb⟩)

#print axioms vp_direct_subimage
#print axioms vp_direct_subimage_stable
end UltimateL.RouteCol

