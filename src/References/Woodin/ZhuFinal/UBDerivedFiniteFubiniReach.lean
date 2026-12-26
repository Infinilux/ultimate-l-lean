import UBDerivedFiniteFubiniAll
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpIterReached / vp_iter_reached_m (F B r n V) in M using Z.1 :=
  ⟪∀t∈F,(t∈B∨∃ i,rd_entry0_sat_l(t,i,r)∧(i∈n∨i=n))→rd_entry0_sat_l(t,B,V)⟫

include Z in
/-- Finite attractor ranks give actual finite iterated-measure
coverage, rather than just an externally finite play. A target
set can persist on a measure-one successor fiber at every hit. -/
theorem vp_finite_iter_reach {w F P X U E G D B Q r:M.Domain}(hw:M.IsOmega w)
    (pow:M.IsPowerSetOf P F)(gf:M.IsSetFunctionFromTo J G w D)
    (law:∀ n V,Rd_entry_d n V G→VpIterTable (M:=M) F P X U E G n V)
    (ult:Maximal_d (ℳ:=M) X U)
    (next:∀ t q,M.mem t F→M.mem q X→∃s,ChoiceNext E t q s)
    (typed:∀ t q s,ChoiceNext E t q s→M.mem s F)
    (bF:M.MemberSubset B F)(rank:RankedULarge Z F X U E B Q w r)
    (stable:∀ t,M.mem t B→∃ A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→M.mem s B):
    ∀ n V,Rd_entry_d n V G→VpIterReached (M:=M) F B r n V:=by
  obtainₛ Bad,br:=⟪n∈w | ∃V,rd_entry0_sat_l(n,V,G)∧¬VpIterReached(F,B,r,n,V)⟫
  have no:∀n,¬M.mem n Bad:=by
    intro n nb
    obtain ⟨n,nb,min⟩:=KP.mem_minimal_exists_d K ⟨n,nb⟩
    obtain ⟨nw,V,nv,ng⟩:=(br n).mp nb
    apply ng
    intro t tf good
    have read:=vp_iter_table_read Z (law n V nv)
    rcases omega_cases_l K hw nw with zero|⟨m,mw,succ⟩
    · have tb:M.mem t B:=by
        rcases good with h|⟨i,ti,le⟩
        · exact h
        · rcases le with l|eq
          · exact (zero i l).elim
          · apply Classical.byContradiction
            intro not
            obtain ⟨A,au,desc⟩:=rank.inside t (rank.rank.input_mem_of_pairMember ti) not
            obtain ⟨q,qa⟩:=ult.2.1 A au
            obtain ⟨s,qs⟩:=next t q tf (ult.1.1 A au q qa)
            have d:=desc q s qa (typed t q s qs) qs
            obtain ⟨j,jw,sj⟩:=rank.rank.2.2 s d.1
            exact zero j ((eq j).mp (d.2 i j ti sj))
      exact (read t B).mpr ⟨tf,(pow B).mpr bF,.inl ⟨zero,tb⟩⟩
    · obtain ⟨H,hD,mh⟩:=gf.2.2 m mw
      have ih:VpIterReached (M:=M) F B r m H:=Classical.byContradiction fun bad=>
        min m ((br m).mpr ⟨mw,H,mh,bad⟩) succ.predecessor_mem
      obtain ⟨A,au,hit⟩:∃ A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→Rd_entry_d s B H:=by
        rcases good with tb|⟨i,ti,le⟩
        · obtain ⟨A,au,st⟩:=stable t tb
          exact ⟨A,au,fun q s qa qs=>ih s (typed t q s qs) (.inl (st q s qa qs))⟩
        · by_cases tb:M.mem t B
          · obtain ⟨A,au,st⟩:=stable t tb
            exact ⟨A,au,fun q s qa qs=>ih s (typed t q s qs) (.inl (st q s qa qs))⟩
          · obtain ⟨A,au,desc⟩:=rank.inside t (rank.rank.input_mem_of_pairMember ti) tb
            refine ⟨A,au,fun q s qa qs=>?_⟩
            have ds:=desc q s qa (typed t q s qs) qs
            obtain ⟨j,jw,sj⟩:=rank.rank.2.2 s ds.1
            have ji:=ds.2 i j ti sj
            have jn:M.mem j n:=le.elim (fun inn=>(rank.ordinal.mem nw).transitive i inn j ji) (fun eq=>(Z.1.eq_of_same_members i n eq) ▸ ji)
            exact ih s (typed t q s qs) (.inr ⟨j,sj,(succ j).mp jn⟩)
      obtain ⟨A',ar⟩:=vp_iter_fiber_exists Z X E H t B
      have a'u:=ult.1.2.2.1 A A' au (fun q qa=>by
        have qx:=ult.1.1 A au q qa
        obtain ⟨s,qs⟩:=next t q tf qx
        exact (ar q).mpr ⟨qx,s,qs,hit q s qa qs⟩) (fun q qa=>((ar q).mp qa).1)
      exact (read t B).mpr ⟨tf,(pow B).mpr bF,.inr ⟨m,H,succ,mh,A',a'u,ar⟩⟩
  intro n V nv
  exact Classical.byContradiction fun bad=>no n ((br n).mpr ⟨gf.input_mem_of_pairMember nv,V,nv,bad⟩)

#print axioms vp_finite_iter_reach
end UltimateL.HODSeat.RelativeDegree.Vopenka
