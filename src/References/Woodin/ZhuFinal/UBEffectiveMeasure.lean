import UBEffectiveCone
import ColumnLocalRudDegreeMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate EffCone / effCone_m (w R T c A) in M using Z.1 :=
  ⟪∀x∈R,∀d,VpRudLe(w,T,c,x)→VpRudDegree(w,R,T,x,d)→d∈A⟫
set_predicate EffMartin / effMartin_m (w R T D U) in M using Z.1 :=
  ⟪∀A,A∈U↔A⊆D∧∃c∈R,EffCone(w,R,T,c,A)⟫

include Z in
theorem eff_martin_exists (w R S D : M.Domain) : ∃ U,EffMartin w R S D U := by
  obtainₛ U,h := ⟪A ∈ 𝒫(D) | ∃ c ∈ R, EffCone(w,R,S,c,A)⟫
  exact ⟨U,h⟩

/-- The cone measure is a true internal maximal proper filter on the
actual quotient of constructibility degrees. -/
theorem eff_martin_maximal {w R S D U F E L H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (base:EffGameBase Z w S F E L H)
    (space : VpRudSpace w R S D) (law : EffMartin w R S D U) :
    Maximal_d (ℳ:=M) D U := by
  have filt : IsFilter_d (ℳ:=M) D U := by
    refine ⟨fun A h => ((law A).mp h).1,?_,?_,?_⟩
    · obtain ⟨z,_,zw⟩ := real.1.1.1
      obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
      have cr := (real.2 c).mpr (fn0_function_l K cf)
      exact (law D).mpr ⟨fun _ h => h,c,cr,fun x xr d _ degree => (space d).mpr ⟨x,xr,degree⟩⟩
    · intro A B au ab bd
      obtain ⟨_,c,cr,cone⟩ := (law A).mp au
      exact (law B).mpr ⟨bd,c,cr,fun x xr d cx degree => ab d (cone x xr d cx degree)⟩
    · intro A B au bu
      obtain ⟨sub,c,cr,ca⟩ := (law A).mp au
      obtain ⟨_,b,br,cb⟩ := (law B).mp bu
      obtain ⟨p,pr,cp,bp⟩ := eff_game_join Z real base cr br
      obtainₛ C,h := ⟪d ∈ A | d ∈ B⟫
      refine ⟨C,(law C).mpr ⟨fun d cd => sub d ((h d).mp cd).1,p,pr,?_⟩,
        fun d hd => ((h d).mp hd).1,fun d hd => ((h d).mp hd).2⟩
      intro x xr d px degree
      exact (h d).mpr ⟨ca x xr d (vp_rud_le_trans Z real.1 cp px) degree,
        cb x xr d (vp_rud_le_trans Z real.1 bp px) degree⟩
  have proper : Proper_d (ℳ:=M) U := by
    intro A au
    obtain ⟨_,c,cr,cone⟩ := (law A).mp au
    obtain ⟨d,degree⟩ := vp_rud_degree_exists Z (w:=w) (R:=R) (T:=S) (y:=c)
    exact ⟨d,cone c cr d (vp_rud_le_refl Z real.1) degree⟩
  apply maximal_of_decides_d K filt proper
  intro A B sub diff
  obtainₛ C,h := ⟪x ∈ R | ∃ d ∈ A, VpRudDegree(w,R,S,x,d)⟫
  have cs : M.MemberSubset C R := fun x xc => ((h x).mp xc).1
  have inv x y (xr : M.mem x R) (yr : M.mem y R) (xy : VpRudLe w S x y) (yx : VpRudLe w S y x) :
      M.mem x C ↔ M.mem y C := by
    have one {x y : M.Domain} (xr : M.mem x R) (yr : M.mem y R) (xy : VpRudLe w S x y)
        (yx : VpRudLe w S y x) (xc : M.mem x C) : M.mem y C := by
      obtain ⟨_,d,da,dx⟩ := (h x).mp xc
      obtain ⟨q,dy⟩ := vp_rud_degree_exists Z (w:=w) (R:=R) (T:=S) (y:=y)
      obtain rfl := (vp_rud_degree_eq Z real.1 xr yr dx dy).mpr ⟨xy,yx⟩
      exact (h y).mpr ⟨yr,d,da,dy⟩
    exact ⟨one xr yr xy yx,one yr xr yx xy⟩
  obtain ⟨c,cr,dec⟩ := eff_cone_dichotomy Z real ad base cs inv
  rcases dec with yes|no
  · refine .inl ((law A).mpr ⟨sub,c,cr,?_⟩)
    intro x xr d cx deg
    obtain ⟨_,q,qa,qx⟩ := (h x).mp (yes x xr cx)
    exact ((vp_rud_degree_eq Z real.1 xr xr qx deg).mpr
      ⟨vp_rud_le_refl Z real.1,vp_rud_le_refl Z real.1⟩) ▸ qa
  · refine .inr ((law B).mpr ⟨fun d db => ((diff d).mp db).1,c,cr,?_⟩)
    intro x xr d cx deg
    exact (diff d).mpr ⟨(space d).mpr ⟨x,xr,deg⟩,
      fun da => no x xr cx ((h x).mpr ⟨xr,d,da,deg⟩)⟩

/-- Countable completeness does not use a selector for all degree
representatives: choose only a sequence of cone bases via actual DC. -/
theorem eff_martin_complete {w R S D U N : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (tr:M.TransitiveSet S)(rud:Rd_closed_d S)(wh:M.mem w S)(nh:M.mem N S)(np:Npair_d J w N)
    (space : VpRudSpace w R S D) (law : EffMartin w R S D U) :
    FilterZF.Cc_d (M:=M) w D U := by
  intro F ff
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ EffCone(w,R,S,c,A)⟫ using J
  have total i (iw : M.mem i w) : ∃ c,M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,cone⟩ := (law A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,cone⟩⟩
  obtain ⟨f,fn,pick⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨c,cr,upper⟩ := eff_array_pack Z real tr rud wh nh np fn
  obtain ⟨d,degree⟩ := vp_rud_degree_exists Z (w:=w) (R:=R) (T:=S) (y:=c)
  refine ⟨d,(space d).mpr ⟨c,cr,degree⟩,?_⟩
  intro i A iw ia
  obtain ⟨b,br,ib⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ii,cone⟩ := (read i b).mp (pick i b ib)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ii
  exact cone c cr d (upper i b ib) degree

#print axioms eff_martin_exists
#print axioms eff_martin_maximal
#print axioms eff_martin_complete
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
