import UBVopenkaOrdinalLosBoolean
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

/-- A labelled obstruction certificate. E(u,i,v) means v is an
immediate admissible extension of u covering local index i.
A dead node has a label all of whose extensions have smaller rank. -/
set_predicate VpDeadCert / vpDeadCert_m (T L E Y γ r) in M :=
  ⟪Y ⊆ T ∧ Formula.satisfies_isOrdinal_iff(γ) ∧ Fn0_d(Y,γ,r) ∧
    (∀ u ∈ Y,∀ a,rd_entry0_sat_l(u,a,r) → ∃ i ∈ L,∀ v ∈ T,
      VpHere(E,u,i,v) → ∃ b,rd_entry0_sat_l(v,b,r) ∧ b ∈ a)⟫
set_predicate VpDeadRank / vpDeadRank_m (T L E u a) in M :=
  ⟪∃ Y γ r,VpDeadCert(T,L,E,Y,γ,r) ∧ rd_entry0_sat_l(u,a,r)⟫
set_predicate VpLeastDeadRank / vpLeastDeadRank_m (T L E u a) in M :=
  ⟪VpDeadRank(T,L,E,u,a) ∧ ∀ b ∈ a,¬ VpDeadRank(T,L,E,u,b)⟫

theorem vp_dead_rank_ord {T L E u a : M.Domain}
    (rank : VpDeadRank T L E u a) : M.mem u T ∧ M.IsOrdinal a := by
  obtain ⟨Y,γ,r,cert,ua⟩ := rank
  have bound := cert.2.2.1.bound_l ua
  exact ⟨cert.1 u bound.1,cert.2.1.mem bound.2⟩

include Z in
theorem vp_least_dead_rank {T L E u a : M.Domain}
    (rank : VpDeadRank T L E u a) :
    ∃ b,VpLeastDeadRank T L E u b := by
  let φ : UnarySchema 4 := ⟨closedₛ vpDeadRank_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[T,L,E,u].get i,fun _=>T⟩
  have read y : φ.denote ρ y ↔ VpDeadRank T L E u y := by
    simp only [φ,schema_eval,vpDeadRank_sat_l Z.1]
    rfl
  obtain ⟨b,_,bb,least⟩ := ZF.ordinal_min_l Z φ ρ (vp_dead_rank_ord rank).2 ((read a).mpr rank)
  exact ⟨b,(read b).mp bb,fun c cb hc=>least c cb ((read c).mpr hc)⟩

include Z in
theorem vp_least_dead_unique {T L E u a b : M.Domain}
    (x : VpLeastDeadRank T L E u a) (y : VpLeastDeadRank T L E u b) : a=b := by
  rcases KP.ordinal_trichotomy_l K (vp_dead_rank_ord x.1).2 (vp_dead_rank_ord y.1).2 with eq|lt|gt
  · exact eq
  · exact (y.2 a lt x.1).elim
  · exact (x.2 b gt y.1).elim

include Z in
/-- Minimum attainable dead rank can be chosen globally, with an
actual single rank function whose certificates still satisfy the
strict decrease inequality. No transfinite recursion or external WF. -/
theorem vp_dead_min_table (T L E : M.Domain) :
    ∃ Y γ r,VpDeadCert T L E Y γ r ∧
      (∀ u,M.mem u Y ↔ ∃ a,VpDeadRank T L E u a) ∧
      (∀ u a,Rd_entry_d u a r ↔ VpLeastDeadRank T L E u a) := by
  obtainₛ Y,yd := ⟪u ∈ T | ∃ a,VpDeadRank(T,L,E,u,a)⟫
  have killed u : M.mem u Y ↔ ∃ a,VpDeadRank T L E u a :=
    (yd u).trans ⟨And.right,fun ⟨a,h⟩=>⟨(vp_dead_rank_ord h).1,a,h⟩⟩
  let φ : BinarySchema 3 := ⟨closedₛ vpLeastDeadRank_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[T,L,E].get i,fun _=>T⟩
  have read u a : φ.denote ρ u a ↔ VpLeastDeadRank T L E u a := by
    simp only [φ,schema_eval,vpLeastDeadRank_sat_l Z.1]; rfl
  have total u (uy : M.mem u Y) : ∃ a,φ.denote ρ u a := by
    obtain ⟨a,h⟩ := (killed u).mp uy
    exact (vp_least_dead_rank Z h).imp fun b h=>(read u b).mpr h
  have unique u (_ : M.mem u Y) a b (ha : φ.denote ρ u a) (hb : φ.denote ρ u b) : a=b :=
    vp_least_dead_unique Z ((read u a).mp ha) ((read u b).mp hb)
  obtain ⟨B,cover⟩ := ZF.collection_exists_d Z φ ρ Y total
  obtain ⟨r,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (source:=Y) (target:=B) total unique
    (fun u a uy ha=>(cover u uy).elim fun b hb=>(unique u uy a b ha hb.2).symm ▸ hb.1)
  have min u a : Rd_entry_d u a r ↔ VpLeastDeadRank T L E u a :=
    (law u a).trans ⟨fun h=>(read u a).mp h.2,fun h=>⟨(killed u).mpr ⟨a,h.1⟩,(read u a).mpr h⟩⟩
  obtain ⟨C,pair⟩ := KP.exists_pair K B B
  obtain ⟨γ,ord,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) C
  have rg : M.IsSetFunctionFromTo J r Y γ := by
    refine ⟨fn.1,fn.2.1,fun u uy=>?_⟩
    obtain ⟨a,aB,ua⟩ := fn.2.2 u uy
    exact ⟨a,bound B ((pair B).mpr (.inl rfl)) a aB (vp_dead_rank_ord ((min u a).mp ua).1).2,ua⟩
  refine ⟨Y,γ,r,⟨fun u uy=>((yd u).mp uy).1,ord,fn0_of_function_l K rg,?_⟩,killed,min⟩
  intro u uy a ua
  have mr := (min u a).mp ua
  obtain ⟨Y',γ',r',cert,ua'⟩ := mr.1
  obtain ⟨i,iL,block⟩ := cert.2.2.2 u (cert.2.2.1.bound_l ua').1 a ua'
  refine ⟨i,iL,fun v vt rel=>?_⟩
  obtain ⟨b,vb,ba⟩ := block v vt rel
  have vd : VpDeadRank T L E v b := ⟨Y',γ',r',cert,vb⟩
  have vy := (killed v).mpr ⟨b,vd⟩
  obtain ⟨c,cγ,vc⟩ := rg.2.2 v vy
  have mc := (min v c).mp vc
  have oc := (vp_dead_rank_ord mc.1).2
  have ob := (vp_dead_rank_ord vd).2
  refine ⟨c,vc,?_⟩
  rcases KP.ordinal_trichotomy_l K oc ob with eq|lt|gt
  · exact eq.symm ▸ ba
  · exact (ord.mem (rg.output_mem_of_pairMember ua)).transitive b ba c lt
  · exact (mc.2 b gt vd).elim

#print axioms vp_dead_min_table
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
