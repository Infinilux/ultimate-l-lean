import ColumnDirectNestedStable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_ordinal_sub {D U V F X γ Y o:M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (og:M.mem o γ) (ord:M.IsOrdinal γ)
    (space:M.IsFunctionSpace J Y D γ) (secs:RelSectionSet D F V X)
    (all:∀d C,Rd_entry_d d C F→M.MemberSubset γ C) (γV:M.MemberSubset γ V):
    M.MemberSubset Y X∧∀f g,M.mem f X→M.mem g Y→RelLt U f g→∃t,M.mem t Y∧RelEq U f t := by
  have sub:M.MemberSubset Y X:=by
    intro f fy
    have ff:=(space f).mp fy
    have fn:=fn0_of_function_l K ff
    refine (secs f).mpr ⟨⟨?_,?_⟩,?_⟩
    · intro z zf
      obtain ⟨d,dd,y,yg,p,q,px,qxy,pz⟩:=fn.1 z zf
      exact ⟨d,dd,y,γV y yg,p,q,px,qxy,pz⟩
    · refine ⟨?_,?_⟩
      · intro x xr
        obtain ⟨y,yg,xy⟩:=fn.2.1 x xr
        exact ⟨y,γV y yg,xy⟩
      · intro x xr y yV z zV xy xz
        exact ff.1.2 x y z xy xz
    · intro d C v dc dv
      exact all d C dc v (ff.output_mem_of_pairMember dv)
  refine ⟨sub,?_⟩
  intro f g fx gy rel
  obtain ⟨A,au,hit⟩:=rel
  obtain ⟨t,ty,rr⟩:=factor_truncate_section Z og secs space fx (ultra.1.1 A au)
    (fun d da=>by
      obtain ⟨y,z,dy,dz,yz⟩:=hit d da
      exact ⟨y,ord.transitive z (((space g).mp gy).output_mem_of_pairMember dz) y yz,dy⟩)
  exact ⟨t,ty,A,au,rr⟩

include Z in
theorem vp_direct_ordinal_stable {D U V V' F F' X X' γ Y o Q Q' h h' B B':M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (og:M.mem o γ) (ord:M.IsOrdinal γ)
    (space:M.IsFunctionSpace J Y D γ) (secs:RelSectionSet D F V X) (secs':RelSectionSet D F' V' X')
    (all:∀d C,Rd_entry_d d C F→M.MemberSubset γ C) (γV:M.MemberSubset γ V)
    (all':∀d C,Rd_entry_d d C F'→M.MemberSubset γ C) (γV':M.MemberSubset γ V')
    (r:VpDirectRead U X Q h B) (s:VpDirectRead U X' Q' h' B'):
    ∀f a b,M.mem f Y→VpDirectValue Q h f a→VpDirectValue Q' h' f b→a=b := by
  obtain ⟨sub,down⟩:=vp_direct_ordinal_sub Z ultra og ord space secs all γV
  obtain ⟨sub',down'⟩:=vp_direct_ordinal_sub Z ultra og ord space secs' all' γV'
  exact vp_direct_subimage_stable Z r s sub sub' down down'

#print axioms vp_direct_ordinal_sub
#print axioms vp_direct_ordinal_stable
end UltimateL.RouteCol

