import YesMetaZFC.SetTheory.InnerModel.Relative.CountableLevel
import UltimateL_WoodinGHReadyNativeRank
import LocalPacketFamily
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteOrdGame UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}} (Z:M.Models ZF) (W:M.Models ZFC)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

/-- Actual finitely rudimentarily generated reducibility with one
fixed HC base T (rather than a full constructibility degree).
The actual omega closure is first-order, including nonstandard
internal finite stages. -/
set_predicate VpRudLe / vp_rud_le_m (w T x y) in M using Z.1 :=
  ⟪∃ S C,OrdPacketSeed(T,y,S)∧rd_iter_sat_l(S,w,C)∧x∈C⟫

include Z in
theorem vp_rud_le_closure {w T x y:M.Domain}(hw:M.IsOmega w):
    VpRudLe w T x y↔
      ∃S C,Seed (M:=M) T y S∧Rd_closure_d S C∧M.mem x C:=by
  constructor
  · rintro ⟨S,C,s,lev,xc⟩
    exact ⟨S,C,s,⟨w,(omega0_iff_l P hw).mpr rfl,lev⟩,xc⟩
  · rintro ⟨S,C,s,⟨ω,ow,lev⟩,xc⟩
    obtain rfl:ω=w:=(omega0_iff_l P hw).mp ow
    exact ⟨S,C,s,lev,xc⟩

include Z in
theorem vp_rud_le_refl {w T x:M.Domain}(hw:M.IsOmega w):VpRudLe w T x x:=by
  obtain ⟨S,s⟩:=seed_exists Z T x
  obtain ⟨C,c⟩:=rd_closure_exists_l P S
  have sub: M.MemberSubset S C:=(rd_closure_spec_l P c).2.1
  have xs:M.mem x S:=by obtain ⟨p,pr,tc⟩:=s;exact tc.1 p tc.2.1 x ((pr x).mpr (.inr rfl))
  exact (vp_rud_le_closure Z hw).mpr ⟨S,C,s,c,sub _ xs⟩

include Z in
theorem vp_rud_le_trans {w T x y z:M.Domain}(hw:M.IsOmega w)
    (xy:VpRudLe w T x y)(yz:VpRudLe w T y z):VpRudLe w T x z:=by
  obtain ⟨S,C,sy,cy,xc⟩:=(vp_rud_le_closure Z hw).mp xy
  obtain ⟨U,D,sz,cz,yd⟩:=(vp_rud_le_closure Z hw).mp yz
  have dt:=rd_closure_transitive_l P sz.transitive cz
  have ⟨dc,ud,min⟩:=rd_closure_spec_l P cz
  have td:M.mem T D:=by obtain ⟨p,pr,tc⟩:=sz;exact ud _ (tc.1 p tc.2.1 T ((pr T).mpr (.inl rfl)))
  obtain ⟨p,pd,pr⟩:=gh_rud_pair Z dc T y td yd
  obtain ⟨p',pr',tc'⟩:=sy
  have eq:=Z.1.eq_of_same_members p' p (fun u=>(pr' u).trans (pr u).symm)
  have sd:M.MemberSubset S D:=tc'.2.2 D dt (eq.symm▸pd)
  exact (vp_rud_le_closure Z hw).mpr ⟨U,D,sz,cz,(rd_closure_spec_l P cy).2.2 D dc sd x xc⟩

include Z in
theorem vp_rud_le_constructible {w T x y S:M.Domain}
    (hw:M.IsOmega w)(s:Seed (M:=M) T y S)(xy:VpRudLe w T x y):La_d S x:=by
  obtain ⟨U,C,us,cl,xc⟩:=(vp_rud_le_closure Z hw).mp xy
  obtain rfl:=s.unique Z us
  obtain ⟨J',lev⟩:=ja_value_exists_l (S:=S) P w
  have stage:Ja_d (M:=M) S w J':=⟨hw.isOrdinal K,lev⟩
  have rud:=plain_jensen_limit_rud Z (hw.isLimitOrdinal K) stage
  have sub: M.MemberSubset C J':=(rd_closure_spec_l P cl).2.2 J' rud (ja_seed_l S P lev)
  exact ⟨w,J',stage,sub _ xc⟩

include Z W in
theorem vp_rud_hull_counted {w T y S C:M.Domain}
    (hw:M.IsOmega w)(s:Seed (M:=M) T y S)(sc:M.CardinalLessOrEqual J S w)
    (c:Rd_closure_d S C):M.CardinalLessOrEqual J C w:=by
  obtain ⟨D,lev⟩:=ja_value_exists_l (S:=S) P w
  have stage:Ja_d (M:=M) S w D:=⟨hw.isOrdinal K,lev⟩
  have rud:=plain_jensen_limit_rud Z (hw.isLimitOrdinal K) stage
  have sub:M.MemberSubset C D:=(rd_closure_spec_l P c).2.2 D rud (ja_seed_l S P lev)
  have cnt:=ja_countable_l W hw s.transitive (hw.isOrdinal K) sc ((ZF.exists_identityBijection Z J w).imp fun _ h=>h.1) lev
  obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J sub
  obtain ⟨j,jj⟩:=cnt
  exact ZF.exists_compositionInjection Z J ii jj

#print axioms vp_rud_le_closure
#print axioms vp_rud_le_refl
#print axioms vp_rud_le_trans
#print axioms vp_rud_le_constructible
#print axioms vp_rud_hull_counted
end UltimateL.RouteCol

