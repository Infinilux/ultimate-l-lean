import ColumnDirectOrdinalStable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_subset_image {D U V F X γ Y o Q h B p a:M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (og:M.mem o γ)
    (space:M.IsFunctionSpace J Y D γ) (secs:RelSectionSet D F V X)
    (sub:M.MemberSubset Y X) (read:VpDirectRead U X Q h B)
    (pa:VpDirectValue Q h p a)
    (vals:∀d t,Rd_entry_d d t p→M.MemberSubset t γ):
    ∀b,M.mem b a↔∃f,M.mem f Y∧VpDirectValue Q h f b∧RelLt U f p := by
  intro b
  constructor
  · intro ba
    obtain ⟨g,gx,gb⟩:=read.onto b (read.trans a (read.bounds p a pa).2 b ba)
    obtain ⟨A,au,hit⟩:=(read.mem_read g p b a gb pa).mpr ba
    obtain ⟨f,fy,fr⟩:=factor_truncate_section Z og secs space gx (ultra.1.1 A au)
      (fun d da=>by
        obtain ⟨u,t,du,dt,ut⟩:=hit d da
        exact ⟨u,vals d t dt u ut,du⟩)
    obtain ⟨c,_,fc⟩:=read.total f (sub f fy)
    have eq:b=c:=(read.eq_read g f b c gb fc).mp ⟨A,au,fr⟩
    exact ⟨f,fy,eq.symm ▸ fc,(read.mem_read f p b a (eq.symm ▸ fc) pa).mpr ba⟩
  · rintro ⟨f,fy,fb,fp⟩
    exact (read.mem_read f p b a fb pa).mp fp

include Z in
theorem vp_direct_subset_stable {D U V V' F F' X X' γ Y o Q Q' h h' B B' p a a':M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (og:M.mem o γ) (ord:M.IsOrdinal γ)
    (space:M.IsFunctionSpace J Y D γ) (secs:RelSectionSet D F V X) (secs':RelSectionSet D F' V' X')
    (all:∀d C,Rd_entry_d d C F→M.MemberSubset γ C) (γV:M.MemberSubset γ V)
    (all':∀d C,Rd_entry_d d C F'→M.MemberSubset γ C) (γV':M.MemberSubset γ V')
    (r:VpDirectRead U X Q h B) (s:VpDirectRead U X' Q' h' B')
    (pa:VpDirectValue Q h p a) (pa':VpDirectValue Q' h' p a')
    (vals:∀d t,Rd_entry_d d t p→M.MemberSubset t γ):
    a=a' := by
  obtain ⟨sub,down⟩:=vp_direct_ordinal_sub Z ultra og ord space secs all γV
  obtain ⟨sub',down'⟩:=vp_direct_ordinal_sub Z ultra og ord space secs' all' γV'
  have eq:=vp_direct_subimage_stable Z r s sub sub' down down'
  apply Z.1.eq_of_same_members
  intro b
  rw [vp_direct_subset_image Z ultra og space secs sub r pa vals,
    vp_direct_subset_image Z ultra og space secs' sub' s pa' vals]
  constructor
  · rintro ⟨f,fy,fb,fp⟩
    obtain ⟨c,_,fc⟩:=s.total f (sub' f fy)
    exact ⟨f,fy,(eq f b c fy fb fc).symm ▸ fc,fp⟩
  · rintro ⟨f,fy,fb,fp⟩
    obtain ⟨c,_,fc⟩:=r.total f (sub f fy)
    exact ⟨f,fy,(eq f c b fy fc fb) ▸ fc,fp⟩

#print axioms vp_direct_subset_image
#print axioms vp_direct_subset_stable
end UltimateL.RouteCol

