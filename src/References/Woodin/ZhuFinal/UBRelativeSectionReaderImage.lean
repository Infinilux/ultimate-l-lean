import UBRelativeSectionReaderMod
import UBPointedPosetAbsolute
import OrdGameFollows
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 1800000

include Z W in
theorem degree_reader_image {R S x d : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a) :
    RelDegree R S x d ↔ RelDegree (e.map R) (e.map S) (e.map x) (e.map d) := by
  constructor
  · intro deg a
    constructor
    · intro ad
      obtain ⟨b,bd,rfl⟩ := (e.full d a).mp ad
      exact ⟨e.mem.mpr ((deg b).mp bd).1,(vp_rel_image_iff Z W e ords).mp ((deg b).mp bd).2⟩
    · rintro ⟨ar,ax⟩
      obtain ⟨b,br,rfl⟩ := (e.full R a).mp ar
      exact e.mem.mpr ((deg b).mpr ⟨br,(vp_rel_image_iff Z W e ords).mpr ax⟩)
  · intro deg a
    exact e.mem.symm.trans ((deg (e.map a)).trans
      (and_congr e.mem (vp_rel_image_iff Z W e ords).symm))

theorem reader_re_image {w L r x : N.Domain}
    (lf : N.IsSetFunctionFromTo I L w w) (rf : N.IsSetFunctionFromTo I r w w) :
    Re_d I L r x ↔ Re_d J (e.map L) (e.map r) (e.map x) := by
  refine ⟨re_image Z W e lf rf,?_⟩
  intro up
  obtain ⟨y,_,rel⟩ := re_exists_l I W lf rf
  have eq := e.inj (re_unique_l J Z.1 (re_image Z W e lf rf rel) up)
  exact eq ▸ rel

include Z W in
theorem section_response_image {w R S E L H σ n d v : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real : Baire_d I w R) (lfn : N.IsSetFunctionFromTo I L w w)
    (hfn : N.IsSetFunctionFromTo I H w w) :
    RelResponseValue W w R S E L H σ n d v ↔
      RelResponseValue Z (e.map w) (e.map R) (e.map S) (e.map E) (e.map L) (e.map H)
        (e.map σ) (e.map n) (e.map d) (e.map v) := by
  constructor
  · rintro ⟨r,rr,follow,x,xr,y,yr,l,r',xy,yd,a,ya,nv⟩
    have rf := (real.2 r).mp rr
    refine ⟨e.map r,e.mem.mpr rr,(actual_follows_absolute Z W e false real.1
      (fn0_of_function_l K0 rf)).mp follow,e.map x,e.mem.mpr xr,e.map y,e.mem.mpr yr,
      (reader_re_image Z W e lfn rf).mp l,(reader_re_image Z W e hfn rf).mp r',
      (vp_rel_image_iff Z W e ords).mp xy,(degree_reader_image Z W e ords).mp yd,
      e.map a,(entry_image Z W e _ _ _).mp ya,(entry_image Z W e _ _ _).mp nv⟩
  · rintro ⟨r,rr,follow,x,xr,y,yr,l,r',xy,yd,a,ya,nv⟩
    obtain ⟨r0,r0r,rfl⟩ := (e.full R r).mp rr
    obtain ⟨x0,x0r,rfl⟩ := (e.full R x).mp xr
    obtain ⟨y0,y0r,rfl⟩ := (e.full R y).mp yr
    obtain ⟨b,a0,r,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full ya
    have eb : b=y0 := e.inj eq
    subst b
    have rf := (real.2 r0).mp r0r
    refine ⟨r0,r0r,(actual_follows_absolute Z W e false real.1
      (fn0_of_function_l K0 rf)).mpr follow,x0,x0r,y0,y0r,
      (reader_re_image Z W e lfn rf).mpr l,(reader_re_image Z W e hfn rf).mpr r',
      (vp_rel_image_iff Z W e ords).mpr xy,(degree_reader_image Z W e ords).mpr yd,
      a0,r,(entry_image Z W e _ _ _).mpr nv⟩

#print axioms degree_reader_image
#print axioms section_response_image
end UltimateL.HODSeat.RelativeDegree
