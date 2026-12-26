import ColumnLCFDFailedPartition
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem least_failure_complete {D U κ:M.Domain}
    (ultra:Maximal_d D U) (lim:∀a,M.mem a κ→∃b,M.mem b κ∧M.SuccessorOf b a)
    (min:∀α,M.mem α κ→¬LCFailureAt (M:=M) D U α):
    Ed_complete_d κ D U:=by
  intro α ak F ff
  have fn:=fn0_function_l K ff
  obtainₛ A,ar:=⟪x∈D | ∀i∈α,∀s∈U,rd_entry0_sat_l(i,s,F)→x∈s⟫
  by_cases au:M.mem A U
  · exact ⟨A,au,ar⟩
  · obtainₛ B,br:=⟪x∈D | x∉A⟫
    obtain ⟨P,pow⟩:=ZF.exists_powerSet Z D
    have bu: M.mem B U:=(maximal_decides_d K pow ultra (fun x xa=>((ar x).mp xa).1) br).resolve_left au
    obtain ⟨β,bk,suc⟩:=lim α ak
    obtainₛ (point) G,gf,gr:=⟪i∈β ↦ s∈U | (i∈α∧rd_entry0_sat_l(i,s,F))∨(i=α∧s=B)⟫ using I
    case value =>
      intro i ib
      rcases (suc i).mp ib with ia|eq
      · obtain ⟨s,su,is⟩:=fn.2.2 i ia
        exact ⟨s,su,.inl ⟨ia,is⟩,fun t h=>h.elim (fun h=>fn.1.2 i s t is h.2)
          (fun h=>(KP.mem_irrefl_d K α (h.1 ▸ ia)).elim)⟩
      · have ie:i=α:=Z.1.eq_of_same_members _ _ eq
        subst i
        exact ⟨B,bu,.inr ⟨rfl,rfl⟩,fun t h=>h.elim (fun h=>(KP.mem_irrefl_d K α h.1).elim)
          (fun h=>h.2.symm)⟩
    apply (min β bk ⟨G,fn0_of_function_l K gf,?_⟩).elim
    intro x xd
    by_cases xa:M.mem x A
    · exact ⟨α,suc.predecessor_mem,B,bu,(gr α B).mpr ⟨suc.predecessor_mem,.inr ⟨rfl,rfl⟩⟩,
        fun xb=>((br x).mp xb).2 xa⟩
    · have bad:∃i,M.mem i α∧∃s,M.mem s U∧Rd_entry_d i s F∧¬M.mem x s:=by
        apply Classical.byContradiction
        intro no
        exact xa ((ar x).mpr ⟨xd,fun i ia s su is=>Classical.byContradiction
          (fun h=>no ⟨i,ia,s,su,is,h⟩)⟩)
      obtain ⟨i,ia,s,su,is,ns⟩:=bad
      have ib:=(suc i).mpr (.inl ia)
      exact ⟨i,ib,s,su,(gr i s).mpr ⟨ib,.inl ⟨ia,is⟩⟩,ns⟩

set_predicate LCMissing / lcMissing_m (U F x i) in M :=
  ⟪∃A∈U,rd_entry0_sat_l(i,A,F)∧x∉A⟫
theorem failure_push_measure {w D U κ:M.Domain}
    (hw:M.IsOmega w) (card:M.IsCardinal I κ) (wk:M.mem w κ)
    (ultra:Maximal_d D U) (complete:Ed_complete_d κ D U)
    (fail:LCFailureAt (M:=M) D U κ):
    Measurable_d I κ:=by
  obtain ⟨F,ff,fr⟩:=fail
  let φ:BinarySchema 2:=⟨closedₛ lcMissing_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ:Env M 2:=⟨fun i=>[U,F].get i,fun _=>U⟩
  have read x i:φ.denote ρ x i↔LCMissing (M:=M) U F x i:=by
    simp only [φ,ρ,schema_eval,lcMissing_sat_l Z.1];rfl
  obtain ⟨g,gf,gr⟩:=ZFC.uniformize_formula_l I C φ ρ
    (fun x xd=>by obtain ⟨i,ik,A,au,ia,na⟩:=fr x xd;exact ⟨i,ik,(read x i).mpr ⟨A,au,ia,na⟩⟩)
  have gn:=fn0_of_function_l K gf
  obtain ⟨V,push,maxV⟩:=ed_push_measure_l Z ultra gn
  refine ⟨card,w,V,hw,wk,maxV,?_,ed_push_complete_l Z ultra.1 gn push complete⟩
  intro i s sing sv
  have ik:=maxV.1.1 s sv i ((sing i).mpr rfl)
  obtain ⟨A,au,ia⟩:=(fn0_function_l K ff).2.2 i ik
  obtain ⟨_,B,bu,pull⟩:=(push s).mp sv
  obtain ⟨L,lu,la,lb⟩:=ultra.1.2.2.2 A B au bu
  obtain ⟨x,xl⟩:=ultra.2.1 L lu
  obtain ⟨xd,j,js,xj⟩:=(pull x).mp (lb x xl)
  have ji:j=i:=(sing j).mp js
  subst j
  obtain ⟨A',au',ia',na⟩:=(read x i).mp (gr x i xj)
  obtain rfl:=(fn0_function_l K ff).1.2 i A A' ia ia'
  exact na (la x xl)

theorem actual_cc_measure_measurable {w D U θ:M.Domain}
    (hw:M.IsOmega w) (oD:M.IsOrdinal D) (oθ:M.IsOrdinal θ) (dt:M.mem D θ)
    (ultra:Maximal_d D U) (cc:FilterZF.Cc_d w D U)
    (np:∀i,M.mem i D→∃A,M.mem A U∧¬M.mem i A):
    ∃κ,M.mem κ θ∧Measurable_d I κ:=by
  obtain ⟨κ,ok,le,fail,min⟩:=least_failed_cover C oD np
  have card:=least_failure_cardinal C ok fail min
  have wk:=failure_not_counted C hw cc ultra.1.2.1 ok fail
  have inf:M.IsInfiniteCardinal I w κ:=
    ⟨card,ZF.exists_inclusionInjection Z I (ok.transitive.memberSubset wk)⟩
  have limit:=ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  have lim α (ak:M.mem α κ):∃β,M.mem β κ∧M.SuccessorOf β α:=by
    obtain ⟨β,suc⟩:=KP.exists_successor K α
    obtain ⟨b,bk,ab⟩:=limit.2.2 α ak
    have ob:=ok.mem bk
    have incl:M.MemberSubset β b:=by
      intro x xb
      rcases (suc x).mp xb with xa|eq
      · exact ob.transitive α ab x xa
      · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ab
    rcases (KP.successor_isOrdinal K (ok.mem ak) suc).trichotomy Z.1 ob
      (KP.difference_exists_d K) (KP.intersection_exists_d K β b) with eq|bb|nb
    · exact ⟨β,(Z.1.eq_of_same_members _ _ eq).symm ▸ bk,suc⟩
    · exact ⟨β,ok.transitive b bk β bb,suc⟩
    · exact (KP.mem_irrefl_d K b (incl b nb)).elim
  exact ⟨κ,le.elim (fun eq=>eq.symm ▸ dt) (fun kd=>oθ.transitive D dt κ kd),
    failure_push_measure C hw card wk ultra (least_failure_complete C ultra lim min) fail⟩

#print axioms least_failure_complete
#print axioms failure_push_measure
#print axioms actual_cc_measure_measurable
end UltimateL.RouteCol.LCFD
