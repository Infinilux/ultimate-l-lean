import ColumnDirectWitnessPickRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_class_local_witness {w cf x D A a U o tsec G:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U)
    (tread:∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T)
    {n:Nat} {p:Formula 1 (n+1)} (cl:p.FreeClosed) (fs:Fin n→M.Domain)
    (_gu:M.mem G U) (hit:∀d,M.mem d G→VpLocalTruth (.existsE p) tsec fs d):
    ∃g,VpClassSection cf x D g∧
      ∀d y,M.mem d G→Rd_entry_d d y g→VpLocalWitness p tsec fs d y := by
  let ψ:=vpWitnessPickSchema p cl
  let ρ:=vpWitnessPickEnv G o tsec fs
  have read d y:ψ.denote ρ d y↔(M.mem d G∧VpLocalWitness p tsec fs d y)∨(¬M.mem d G∧y=o):=
    vp_witness_pick_read Z cl G o tsec d y fs
  have supply d (dd:M.mem d D):∃y,ψ.denote ρ d y:=by
    by_cases dg:M.mem d G
    · obtain ⟨y,yes⟩:=(vp_local_exists_read cl tsec fs d).mp (hit d dg)
      exact ⟨y,(read d y).mpr (.inl ⟨dg,yes⟩)⟩
    · exact ⟨o,(read d o).mpr (.inr ⟨dg,rfl⟩)⟩
  have loc d y (dd:M.mem d D) (yes:ψ.denote ρ d y):VpPacketLocal cf x d y:=by
    rcases (read d y).mp yes with ⟨dg,hit'⟩|⟨ng,yo⟩
    · exact vp_local_witness_local Z base.cfFn tread hit'
    · obtain ⟨S,_,ds⟩:=base.cfFn.2.2 d dd
      obtain ⟨T,seed⟩:=seed_exists Z S x
      exact (vp_direct_local_read Z base.cfFn ds seed).mpr
        (yo.symm ▸ la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members base.oe))
  obtain ⟨V,g,gf,gr,gl⟩:=vp_direct_collect_section Z base.hw base.xf base.pair base.cfFn base.ord ψ ρ supply loc
  refine ⟨g,⟨V,fn0_of_function_l K gf,gl⟩,?_⟩
  intro d y dg dy
  exact ((read d y).mp (gr d y dy)).elim And.right (fun h=>(h.1 dg).elim)

#print axioms vp_class_local_witness
end UltimateL.RouteCol

