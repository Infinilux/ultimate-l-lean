import ColumnLocalRudDegreeCore
import ColumnReadyCollapseStage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 3500000

structure EffRudContext (w H y S C:M.Domain):Prop where
  hw:M.IsOmega w
  trH:M.TransitiveSet H
  rudH:Rd_closed_d H
  wh:M.mem w H
  seed:Seed (M:=M) H y S
  cl:Rd_closure_d S C

include Z in
theorem EffRudContext.rud {w H y S C:M.Domain}(c:EffRudContext w H y S C):Rd_closed_d C:=
  (rd_closure_spec_l P c.cl).1
include Z in
theorem EffRudContext.tr {w H y S C:M.Domain}(c:EffRudContext w H y S C):M.TransitiveSet C:=
  rd_closure_transitive_l P c.seed.transitive c.cl
include Z in
theorem EffRudContext.hmem {w H y S C:M.Domain}(c:EffRudContext w H y S C):M.mem H C:=by
  obtain ⟨p,pp,tc⟩:=c.seed
  exact (rd_closure_spec_l P c.cl).2.1 H (tc.1 p tc.2.1 H ((pp H).mpr (.inl rfl)))
include Z in
theorem EffRudContext.ymem {w H y S C:M.Domain}(c:EffRudContext w H y S C):M.mem y C:=by
  obtain ⟨p,pp,tc⟩:=c.seed
  exact (rd_closure_spec_l P c.cl).2.1 y (tc.1 p tc.2.1 y ((pp y).mpr (.inr rfl)))
include Z in
theorem EffRudContext.low {w H y S C:M.Domain}(c:EffRudContext w H y S C){a:M.Domain}(ah:M.mem a H):M.mem a C:=
  c.tr Z H (c.hmem Z) a ah
include Z in
theorem EffRudContext.le {w H y S C:M.Domain}(c:EffRudContext w H y S C){a:M.Domain}(ac:M.mem a C):VpRudLe w H a y:=
  (vp_rud_le_closure Z c.hw).mpr ⟨S,C,c.seed,c.cl,ac⟩
include Z in
theorem EffRudContext.mem {w H y S C:M.Domain}(c:EffRudContext w H y S C){a:M.Domain}(le:VpRudLe w H a y):M.mem a C:=by
  obtain ⟨S',C',s',cl',ac⟩:=(vp_rud_le_closure Z c.hw).mp le
  obtain rfl:=Seed.unique Z s' c.seed
  exact (rd_closure_unique_l P cl' c.cl) ▸ ac

include Z in
theorem eff_context_exists {w H y:M.Domain}(hw:M.IsOmega w)(tr:M.TransitiveSet H)
    (rud:Rd_closed_d H)(wh:M.mem w H):
    ∃ S C,EffRudContext w H y S C:=by
  obtain ⟨S,s⟩:=seed_exists Z H y
  obtain ⟨C,c⟩:=rd_closure_exists_l P S
  exact ⟨S,C,hw,tr,rud,wh,s,c⟩

include Z in
theorem eff_function_subset {H D B f:M.Domain}(rud:Rd_closed_d H)
    (dsub:M.MemberSubset D H)(bsub:M.MemberSubset B H)
    (ff:M.IsSetFunctionFromTo J f D B):M.MemberSubset f H:=by
  intro p pf
  obtain ⟨a,ad,b,bb,h⟩:=(fn0_of_function_l K ff).1 p pf
  exact rud .opair a b a (dsub a ad) (bsub b bb) (dsub a ad) p (rd_opair_value_l Z.1 h)

include Z in
theorem EffRudContext.real_subset {w H y S C:M.Domain}(c:EffRudContext w H y S C)
    {a:M.Domain}(af:M.IsSetFunctionFromTo J a w w):M.MemberSubset a H:=
  eff_function_subset Z c.rudH (c.trH w c.wh) (c.trH w c.wh) af

include Z in
theorem EffRudContext.enclose {w H y S C:M.Domain}(c:EffRudContext w H y S C)
    {a:M.Domain}(ac:M.mem a C)(sub:M.MemberSubset a H):VpEnclosed C a:=by
  obtain ⟨T,tc,tr,_,at'⟩:=rd_bounded_enclosed_l K (c.rud Z) (c.hmem Z) c.trH ac sub
  exact ⟨T,tc,tr,at'⟩

include Z in
theorem EffRudContext.enclose_low {w H y S C:M.Domain}(c:EffRudContext w H y S C)
    {a:M.Domain}(ah:M.mem a H):VpEnclosed C a:=
  ⟨H,c.hmem Z,c.trH,ah⟩

include Z in
theorem EffRudContext.sep {w H y S C X A:M.Domain}(c:EffRudContext w H y S C)
    {n}(φ:Delta0UnarySchema n)(ρ:Env M n)(inside:∀i,VpEnclosed C (ρ.bound i))
    (xi:VpEnclosed C X)(law:∀a,M.mem a A↔M.mem a X∧φ.toUnarySchema.denote ρ a):
    M.mem A C:=by
  obtain ⟨U,uc,ut,_⟩:=rd_transitive_enclosed_l K (c.rud Z) (c.hmem Z) c.trH
  obtain ⟨V,vc,_,vr⟩:=vp_enclosed_separation Z (c.rud Z) (c.tr Z) uc ut φ ρ inside xi
  exact Z.1.eq_of_same_members V A (fun a=>(vr a).trans (law a).symm) ▸ vc

#print axioms eff_context_exists
#print axioms EffRudContext.mem
#print axioms EffRudContext.sep
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
