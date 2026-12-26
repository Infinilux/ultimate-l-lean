import ColumnZhuClassCommon
import ColumnDirectLocalTruth
import ColumnDirectBinaryTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

def ZhuLocal (S x y:M.Domain):Prop:=∃T,Seed (M:=M) S x T∧La_d T y

include Z in
theorem zhu_local_read {S x T y:M.Domain}(seed:Seed (M:=M) S x T):
    ZhuLocal S x y↔La_d T y:=by
  constructor
  · rintro ⟨T',seed',la⟩
    exact seed'.unique Z seed ▸ la
  · intro la
    exact ⟨T,seed,la⟩

include Z in
theorem zhu_collect_section {w R S:M.Domain}
    (real:Baire_d J w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    {n:Nat}(ψ:BinarySchema n)(ρ:Env M n)
    (supply:∀x,M.mem x R→∃y,ψ.denote ρ x y)
    (loc:∀x y,M.mem x R→ψ.denote ρ x y→ZhuLocal S x y):
    ∃g,ZhuSection R S g∧∀x y,Rd_entry_d x y g→ψ.denote ρ x y:=by
  obtain ⟨V,vr⟩:=ZF.collection_exists_d Z ψ ρ R supply
  obtain ⟨L,lr⟩:=vp_direct_binary_table Z ψ ρ R V
  obtain ⟨g,gf,gr⟩:=degree_od_uniformize Z (S:=S) (D:=R) (P:=L) (Y:=V) (fun x xr=>by
    obtain ⟨y,yv,xy⟩:=vr x xr
    obtain ⟨T,seed,la⟩:=loc x y xr xy
    obtain ⟨p,pair⟩:=J.total S x
    have ob:=relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair y la
    exact ⟨y,yv,(lr x y).mpr ⟨xr,yv,xy⟩,p,pair,ob⟩)
  have read x y (xy:Rd_entry_d x y g):ψ.denote ρ x y:=((lr x y).mp (gr x y xy)).2.2
  exact ⟨g,⟨V,fn0_of_function_l K gf,fun x y xy=>loc x y (gf.input_mem_of_pairMember xy) (read x y xy)⟩,read⟩

set_predicate ZhuSeedRead / zhuSeedRead_m (S x T) in M using Z.1,K :=
  ⟪∃p,pair0_sat_l(p,S,x)∧tc_sat_l(p,T)⟫

structure ZhuLocalFrame (R S tsec:M.Domain):Prop where
  sec:ZhuSection R S tsec
  read:∀x T,Rd_entry_d x T tsec→Seed (M:=M) S x T

include Z in
theorem zhu_seed_section {w R S:M.Domain}
    (real:Baire_d J w R)(ord:∀a,M.mem a S→M.IsOrdinal a):
    ∃tsec,ZhuLocalFrame R S tsec:=by
  let ψ:BinarySchema 1:=⟨closedₛ zhuSeedRead_m (.bound 2) (.bound 1) .newest⟩
  let ρ:Env M 1:=⟨fun _=>S,fun _=>S⟩
  have read x T:ψ.denote ρ x T↔Seed (M:=M) S x T:=by
    simp only [ψ,ρ,schema_eval,zhuSeedRead_sat_l Z];rfl
  obtain ⟨t,ts,tr⟩:=zhu_collect_section Z real ord ψ ρ
    (fun x xr=>by obtain ⟨T,seed⟩:=seed_exists Z S x;exact ⟨T,(read x T).mpr seed⟩)
    (fun x T xr ht=>by
      have seed:Seed (M:=M) S x T:=(read x T).mp ht
      exact ⟨T,seed,la_seed_l T (ZF.models_kpi_l Z)⟩)
  exact ⟨t,ts,fun x T xT=>(read x T).mp (tr x T xT)⟩

#print axioms zhu_collect_section
#print axioms zhu_seed_section
end UltimateL.RouteCol
