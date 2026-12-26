import ColumnReadyFiberUniversal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

set_predicate VpReadyFiberPair / vp_ready_fiber_pair_m (w R f g V a F D z) in M satisfies vp_ready_fiber_pair_read :=
  ⟪∃i∈D,∃p∈R,kpair0_sat_l(z,i,p)∧VpReadyFiberBit(w,R,f,g,V,p,a,F,i)⟫
theorem vp_ready_fiber_pair_delta {n} (w R f g V a F D z : Term n) :
    (vp_ready_fiber_pair_m w R f g V a F D z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (vp_ready_fiber_bit_delta ..)))

set_predicate VpReadyFiberGraph / vp_ready_fiber_graph_m (R P L z) in M satisfies vp_ready_fiber_graph_read :=
  ⟪∃p∈R,∃u∈P,kpair0_sat_l(z,p,u)∧rd_fiber0_sat_l(L,p,u)⟫
theorem vp_ready_fiber_graph_delta {n} (R P L z : Term n) :
    (vp_ready_fiber_graph_m R P L z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_fiber0_delta_l ..)))

/-- A genuine bounded family of decoder fibers yields not just each member,
but the entire ambient powerset object and its real-surjection inside U. -/
theorem vp_ready_power_from_fibers {w R A S U β D F f g V a : M.Domain}
    (real : Baire_d I w R)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (dU : M.mem D U) (fU : M.mem F U) (fu : M.mem f U) (gu : M.mem g U)
    (vU : M.mem V U) (ar : M.mem a R)
    (cover : ∀P,M.MemberSubset P D → ∃p,M.mem p R∧∀i,M.mem i D →
       (M.mem i P ↔ VpReadyFiberBit w R f g V p a F i)) :
    ∃P G,M.mem P U∧M.mem G U∧M.IsPowerSetOf P D∧M.IsSetFunctionFromTo I G R P∧
      M.IsSetSurjectiveOnto I G R P := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real rud rU
  have aU := tr R rU a ar
  obtain ⟨Q,qU,prod⟩ := rud.exists_l K .prod dU rU dU
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ vp_ready_fiber_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ vp_ready_fiber_pair_delta .. }
  let ρ : Env M 8 := ⟨fun i=>[w,R,f,g,V,a,F,D].get i,fun _=>w⟩
  obtain ⟨L,lU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases fu (Fin.cases gu (Fin.cases vU
      (Fin.cases aU (Fin.cases fU (Fin.cases dU (fun i=>i.elim0)))))))))
  have row z : M.mem z L ↔ M.mem z Q∧VpReadyFiberPair w R f g V a F D z := by
    rw [law];simp only [schema_read,φ];rw [vp_ready_fiber_pair_read Z.1];rfl
  have edge i p : Rd_entry_d i p L ↔ M.mem i D∧M.mem p R∧VpReadyFiberBit w R f g V p a F i := by
    constructor
    · rintro ⟨z,ip,zL⟩
      obtain ⟨_,i',id,p',pr,ip',b⟩ := (row z).mp zL
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip ip'
      exact ⟨id,pr,b⟩
    · rintro ⟨id,pr,b⟩
      obtain ⟨z,ip⟩ := I.total i p
      exact ⟨z,ip,(row z).mpr ⟨(prod z).mpr ⟨i,p,id,pr,ip⟩,i,id,p,pr,ip,b⟩⟩
  obtain ⟨P,pU,power⟩ := rud.exists_l K .fibers lU rU lU
  have pp : M.IsPowerSetOf P D := by
    intro C
    constructor
    · intro cp i ic
      obtain ⟨p,pr,h⟩ := (power C).mp cp
      exact ((edge i p).mp ((h i).mp ic)).1
    · intro sub
      obtain ⟨p,pr,h⟩ := cover C sub
      exact (power C).mpr ⟨p,pr,fun i=>⟨fun ic=>(edge i p).mpr ⟨sub i ic,pr,(h i (sub i ic)).mp ic⟩,
        fun ep=>let z := (edge i p).mp ep;(h i z.1).mpr z.2.2⟩⟩
  obtain ⟨Q',qu,prod'⟩ := rud.exists_l K .prod rU pU rU
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ vp_ready_fiber_graph_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ vp_ready_fiber_graph_delta .. }
  let σ : Env M 3 := ⟨fun i=>[R,P,L].get i,fun _=>R⟩
  obtain ⟨G,gU,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qu ψ σ
    (Fin.cases rU (Fin.cases pU (Fin.cases lU (fun i=>i.elim0))))
  have grow z : M.mem z G↔M.mem z Q'∧VpReadyFiberGraph R P L z := by
    rw [read];simp only [schema_read,ψ]
    rw [vp_ready_fiber_graph_read Z.1];rfl
  have gedge p C : Rd_entry_d p C G↔M.mem p R∧M.mem C P∧Rd_fiber_d L p C := by
    constructor
    · rintro ⟨z,pc,zg⟩
      obtain ⟨_,p',pr,c',cp,pc',h⟩ := (grow z).mp zg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
      exact ⟨pr,cp,h⟩
    · rintro ⟨pr,cp,h⟩
      obtain ⟨z,pc⟩ := I.total p C
      exact ⟨z,pc,(grow z).mpr ⟨(prod' z).mpr ⟨p,C,pr,cp,pc⟩,p,pr,C,cp,pc,h⟩⟩
  have total p (pr : M.mem p R) : ∃C,M.mem C P∧Rd_entry_d p C G := by
    obtain ⟨C,cf⟩ := rd_fiber_exists_l K L p
    have cp := (power C).mpr ⟨p,pr,cf⟩
    exact ⟨C,cp,(gedge p C).mpr ⟨pr,cp,cf⟩⟩
  have gf : M.IsSetFunctionFromTo I G R P := by
    refine ⟨⟨?_,?_⟩,?_,total⟩
    · intro z zg
      obtain ⟨_,p,_,c,_,pc,_⟩ := (grow z).mp zg
      exact ⟨p,c,pc⟩
    · intro p c d pc pd
      exact Z.1.eq_of_same_members c d fun i=>(((gedge p c).mp pc).2.2 i).trans
        (((gedge p d).mp pd).2.2 i).symm
    · intro p
      exact ⟨fun pr=>by obtain ⟨C,_,h⟩ := total p pr;exact ⟨C,h⟩,
        fun ⟨C,h⟩=>((gedge p C).mp h).1⟩
  exact ⟨P,G,pU,gU,pp,gf,fun C cp=>by
    obtain ⟨p,pr,h⟩ := (power C).mp cp
    exact ⟨p,pr,(gedge p C).mpr ⟨pr,cp,h⟩⟩⟩

#print axioms vp_ready_power_from_fibers
end UltimateL.RouteCol

