import ColumnLocalRudDegreeCore
import UBRelativeDegreeFactor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

include Z W in
/-- Image of the true finite Rud iteration. The recursion certificate
is Sigma1 with bounded verification, so no exterior wellfoundedness. -/
theorem vp_rud_iter_image {U a D:N.Domain}
    (h:Rd_iter_d U a D):Rd_iter_d (e.map U) (e.map a) (e.map D):=by
  let φ:=rc_value_s rd_iter_op_s
  let ρ:=rd_seed_env_l U
  have hs:φ.schema.denote ρ a D:=(rc_value_sat_l W.1 rd_iter_op_s ρ a D).mpr h
  obtain ⟨E,he⟩:=(φ.sat_l ρ a D).mp hs
  apply (rc_value_sat_l Z.1 rd_iter_op_s _ _ _).mp
  apply (φ.sat_l (rd_seed_env_l (e.map U)) (e.map a) (e.map D)).mpr
  refine ⟨e.map E,(UnarySchema.denote_iff φ.matrix.toUnarySchema _ _).mpr ?_⟩
  have he':=(UnarySchema.denote_iff φ.matrix.toUnarySchema _ E).mp he
  have img:=(delta0_image_l e.map e.inj e.full φ.matrix.delta0 (((ρ.push a).push D).push E)).mp he'
  have env:image_env_l e.map (((ρ.push a).push D).push E)=
      (((rd_seed_env_l (e.map U)).push (e.map a)).push (e.map D)).push (e.map E):=by
    rw [image_env_push_l,image_env_push_l,image_env_push_l]
    rfl
  exact env▸img

include Z W in
theorem vp_rud_le_image {w T x y:N.Domain}
    :
    VpRudLe w T x y↔VpRudLe (e.map w) (e.map T) (e.map x) (e.map y):=by
  obtain ⟨S,sy⟩:=seed_exists W T y
  obtain ⟨D,lev⟩:=rd_iter_exists_l (ZF.models_kpi_l W) S w
  have so:Seed (M:=M) (e.map T) (e.map y) (e.map S):=by
    obtain ⟨p,pp,tc⟩:=sy
    exact ⟨e.map p,image_pair_l e.map e.full pp,
      Tc_d.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) e.map e.inj e.full tc⟩
  have lo:Rd_iter_d (e.map S) (e.map w) (e.map D):=vp_rud_iter_image Z W e lev
  constructor
  · rintro ⟨S',D',sy',lev',xd⟩
    obtain rfl:=sy.unique W sy'
    obtain rfl:=rd_iter_unique_l (ZF.models_kpi_l W) lev lev'
    exact ⟨e.map S,e.map D,so,lo,e.mem.mpr xd⟩
  · rintro ⟨S',D',sy',lev',xd⟩
    obtain rfl:=so.unique Z sy'
    obtain rfl:=rd_iter_unique_l (ZF.models_kpi_l Z) lo lev'
    exact ⟨S,D,sy,lev,e.mem.mp xd⟩

set_predicate VpRudDegree / vp_rud_degree_m (w R T y D) in M using Z.1:=
  ⟪∀x,x∈D↔x∈R∧VpRudLe(w,T,x,y)⟫
set_predicate VpRudGenerators / vp_rud_generators_m (w R T d G) in M using Z.1:=
  ⟪∀y,y∈G↔y∈R∧VpRudDegree(w,R,T,y,d)⟫
set_predicate VpRudSpace / vp_rud_space_m (w R T Δ) in M using Z.1:=
  ⟪∀d,d∈Δ↔∃y∈R,VpRudDegree(w,R,T,y,d)⟫

include Z in
theorem vp_rud_degree_exists {w R T y:M.Domain}:
    ∃D,VpRudDegree w R T y D:=by
  obtainₛ D,read:=⟪x∈R | VpRudLe(w,T,x,y)⟫
  exact ⟨D,read⟩

include Z in
theorem vp_rud_generators_exists {w R T d:M.Domain}:
    ∃G,VpRudGenerators w R T d G:=by
  obtainₛ G,read:=⟪y∈R | VpRudDegree(w,R,T,y,d)⟫
  exact ⟨G,read⟩

include Z in
theorem vp_rud_space_exists {w R T:M.Domain}:∃Δ,VpRudSpace w R T Δ:=by
  obtainₛ U,pow:=⟪𝒫(R)⟫
  obtainₛ D,read:=⟪d∈U | ∃y∈R,VpRudDegree(w,R,T,y,d)⟫
  exact ⟨D,fun d=>(read d).trans ⟨And.right,fun ⟨y,yr,deg⟩=>⟨(pow d).mpr
    (fun x xd=>((deg x).mp xd).1),y,yr,deg⟩⟩⟩

include Z in
theorem vp_rud_degree_eq {w R T x y D E:M.Domain}(hw:M.IsOmega w)
    (xr:M.mem x R)(yr:M.mem y R)(dx:VpRudDegree w R T x D)(dy:VpRudDegree w R T y E):
    D=E↔VpRudLe w T x y∧VpRudLe w T y x:=by
  constructor
  · intro eq
    have xd: M.mem x D:=(dx x).mpr ⟨xr,vp_rud_le_refl Z hw⟩
    have ye: M.mem y E:=(dy y).mpr ⟨yr,vp_rud_le_refl Z hw⟩
    exact ⟨((dy x).mp (eq▸xd)).2,((dx y).mp (eq.symm▸ye)).2⟩
  · rintro ⟨xy,yx⟩
    exact Z.1.eq_of_same_members D E (fun z=>(dx z).trans
      ((and_congr_right fun _=>⟨fun zx=>vp_rud_le_trans Z hw zx xy,fun zy=>vp_rud_le_trans Z hw zy yx⟩).trans (dy z).symm))

include Z in
theorem vp_rud_generator_subset {w R T d G:M.Domain}(hw:M.IsOmega w)
    (gen:VpRudGenerators w R T d G):M.MemberSubset G d:=by
  intro y yg
  obtain ⟨yr,dy⟩:=(gen y).mp yg
  exact (dy y).mpr ⟨yr,vp_rud_le_refl Z hw⟩

#print axioms vp_rud_iter_image
#print axioms vp_rud_le_image
#print axioms vp_rud_degree_exists
#print axioms vp_rud_generators_exists
#print axioms vp_rud_space_exists
#print axioms vp_rud_degree_eq
#print axioms vp_rud_generator_subset
end UltimateL.RouteCol

