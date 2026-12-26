import UBEffectiveMeasure
import ColumnZhuPositiveBodies
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem eff_degree_map {w R H D:M.Domain}(space:VpRudSpace w R H D):
    ∃b,M.IsSetFunctionFromTo J b R D∧M.IsSetSurjectiveOnto J b R D∧
      ∀x d,Rd_entry_d x d b↔M.mem x R∧VpRudDegree w R H x d:=by
  obtainₛ (point) b,bf,br:=⟪x∈R ↦ d∈D | VpRudDegree(w,R,H,x,d)⟫ using J
  case value=>
    intro x xr
    obtain ⟨d,dx⟩:=vp_rud_degree_exists Z (w:=w) (R:=R) (T:=H) (y:=x)
    exact ⟨d,(space d).mpr ⟨x,xr,dx⟩,dx,fun q dq=>Z.1.eq_of_same_members d q (fun y=>(dx y).trans (dq y).symm)⟩
  exact ⟨b,bf,fun d dd=>by obtain ⟨x,xr,dx⟩:=(space d).mp dd
                           exact ⟨x,xr,(br x d).mpr ⟨xr,dx⟩⟩,br⟩

include Z in
theorem eff_degree_subset {w R H x y d q:M.Domain}(hw:M.IsOmega w)
    (xr:M.mem x R)(dx:VpRudDegree w R H x d)(dy:VpRudDegree w R H y q):
    M.MemberSubset d q↔VpRudLe w H x y:=by
  exact ⟨fun sub=>((dy x).mp (sub x ((dx x).mpr ⟨xr,vp_rud_le_refl Z hw⟩))).2,
    fun le z zd=> (dy z).mpr ⟨((dx z).mp zd).1,vp_rud_le_trans Z hw ((dx z).mp zd).2 le⟩⟩

include Z in
theorem eff_zhu_degrees {w R T F E L H N:M.Domain}(real:Baire_d J w R)
    (ad:AD_d J)(dc:Dc_d J w)(base:EffGameBase Z w T F E L H)(nh:M.mem N T)(np:Npair_d J w N):
    ∃D b C U,VpRudSpace w R T D∧ZhuDegreeData Z R D b C∧
      Maximal_d (ℳ:=M) D U∧Cc_d w D U∧ZhuConeMeasure (M:=M) D C U∧
      (∀x d,Rd_entry_d x d b↔M.mem x R∧VpRudDegree w R T x d)∧
      (∀d e,Rd_entry_d d e C↔M.mem d D∧M.mem e D∧M.MemberSubset d e)∧
      (∀p,ZhuPositive (M:=M) b D C p↔∀c,M.mem c R→∃y,M.mem y p∧M.mem y R∧VpRudLe w T c y):=by
  obtain ⟨D,space⟩:=vp_rud_space_exists Z (w:=w) (R:=R) (T:=T)
  obtain ⟨b,bf,bo,br⟩:=eff_degree_map Z space
  obtainₛ C,crl,cr:=⟪d,e∈D | d⊆e⟫ using J
  obtain ⟨U,law⟩:=eff_martin_exists Z w R T D
  have ul:=eff_martin_maximal Z real ad base space law
  have cc:=eff_martin_complete Z real dc base.tr base.rud base.wh nh np space law
  have ne:∃d,M.mem d D:=by
    obtain ⟨z,_,zw⟩:=real.1.1.1
    obtain ⟨x,xf,_⟩:=fn0_constant_l K (A:=w) zw
    obtain ⟨d,dd,_⟩:=bf.2.2 x ((real.2 x).mpr (fn0_function_l K xf))
    exact ⟨d,dd⟩
  have deg:ZhuDegreeData Z R D b C:=by
    refine ⟨bf,bo,ne,fun d dd=>(cr d d).mpr ⟨dd,dd,fun _ h=>h⟩,?_,?_⟩
    · intro d e f de ef
      obtain ⟨dd,_,de⟩:=(cr d e).mp de
      obtain ⟨_,fd,ef⟩:=(cr e f).mp ef
      exact (cr d f).mpr ⟨dd,fd,fun u ud=>ef u (de u ud)⟩
    · intro d e dd ed
      obtain ⟨x,xr,xd⟩:=(space d).mp dd
      obtain ⟨y,yr,ye⟩:=(space e).mp ed
      obtain ⟨p,pr,xp,yp⟩:=eff_game_join Z real base xr yr
      obtain ⟨f,fd,pf⟩:=bf.2.2 p pr
      exact ⟨f,fd,(cr d f).mpr ⟨dd,fd,(eff_degree_subset Z real.1 xr xd ((br p f).mp pf).2).mpr xp⟩,
        (cr e f).mpr ⟨ed,fd,(eff_degree_subset Z real.1 yr ye ((br p f).mp pf).2).mpr yp⟩⟩
  refine ⟨D,b,C,U,space,deg,ul,cc,?_,br,cr,?_⟩
  · intro A
    refine (law A).trans (and_congr_right fun _=>?_ )
    constructor
    · rintro ⟨c,cr',cone⟩
      obtain ⟨d,dd,cd⟩:=bf.2.2 c cr'
      refine ⟨d,dd,fun e ed de=>?_⟩
      obtain ⟨x,xr,xe⟩:=(space e).mp ed
      exact cone x xr e ((eff_degree_subset Z real.1 cr' ((br c d).mp cd).2 xe).mp ((cr d e).mp de).2.2) xe
    · rintro ⟨d,dd,cone⟩
      obtain ⟨c,cr',cd⟩:=(space d).mp dd
      exact ⟨c,cr',fun x xr e cx xe=>cone e ((space e).mpr ⟨x,xr,xe⟩)
        ((cr d e).mpr ⟨dd,(space e).mpr ⟨x,xr,xe⟩,(eff_degree_subset Z real.1 cr' cd xe).mpr cx⟩)⟩
  · intro p
    constructor
    · intro pos c cr'
      obtain ⟨d,dd,cd⟩:=bf.2.2 c cr'
      obtain ⟨y,yp,e,ed,ye,de⟩:=pos d dd
      exact ⟨y,yp,((br y e).mp ye).1,(eff_degree_subset Z real.1 cr' ((br c d).mp cd).2 ((br y e).mp ye).2).mp ((cr d e).mp de).2.2⟩
    · intro pos d dd
      obtain ⟨c,cr',cd⟩:=(space d).mp dd
      obtain ⟨y,yp,yr,cy⟩:=pos c cr'
      obtain ⟨e,ed,ye⟩:=bf.2.2 y yr
      exact ⟨y,yp,e,ed,ye,(cr d e).mpr ⟨dd,ed,(eff_degree_subset Z real.1 cr' cd ((br y e).mp ye).2).mpr cy⟩⟩

#print axioms eff_degree_map
#print axioms eff_degree_subset
#print axioms eff_zhu_degrees
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
