import ColumnVpStrategyCapture
import YesMetaZFC.SetTheory.Ord.Recursion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

set_predicate VpGrowDomain / vpGrowDomain_m (a F) in M :=
  ⟪∀i,i∈a↔∃y,rd_entry0_sat_l(i,y,F)⟫

set_predicate VpGrowRestriction / vpGrowRestriction_m (P' P a) in M :=
  ⟪(∀q∈P',∃i y,kpair0_sat_l(q,i,y))∧
    ∀i y,rd_entry0_sat_l(i,y,P')↔i∈a∧rd_entry0_sat_l(i,y,P)⟫

set_predicate VpGrowBase / vpGrowBase_m (B P F U) in M :=
  ⟪∃a H p q r,VpGrowDomain(a,F)∧VpGrowRestriction(H,P,a)∧
    kpair0_sat_l(p,F,H)∧kpair0_sat_l(q,a,B)∧kpair0_sat_l(r,p,q)∧Tc_d(r,U)⟫

noncomputable def VpGrowStep (B P F Y : M.Domain) : Prop :=
  ∃U,VpGrowBase (M:=M) B P F U∧Jh_step_d U Y

noncomputable def vpGrowStep_m {n} (B P F Y : Term n) : Formula 1 n :=
  .existsE (.conj (vpGrowBase_m B.weaken P.weaken F.weaken .newest)
    (binary_pred_m jh_step_s.schema Fin.elim0 .newest Y.weaken))

theorem vpGrowStep_m_freeClosed {n} (B P F Y : Term n)
    (bc : B.freeSupport=[]) (pc : P.freeSupport=[]) (fc : F.freeSupport=[]) (yc : Y.freeSupport=[]) :
    (vpGrowStep_m B P F Y).FreeClosed := by
  simp only [vpGrowStep_m,Definitional.Formula.FreeClosed]
  exact ⟨vpGrowBase_m_freeClosed _ _ _ _ (by simpa using bc) (by simpa using pc) (by simpa using fc) rfl,
    binary_pred_closed_l _ _ _ _ (fun i=>i.elim0) rfl (by simpa using yc)⟩

include Z in
theorem vpGrowStep_sat_l {n} (ρ : Env M n) (B P F Y : Term n) :
    Formula.satisfies ρ (vpGrowStep_m B P F Y)↔VpGrowStep (M:=M) (B.eval ρ) (P.eval ρ) (F.eval ρ) (Y.eval ρ) := by
  simp only [vpGrowStep_m,VpGrowStep,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    vpGrowBase_sat_l Z.1,binary_pred_sat_l,jh_step_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]


include Z in
theorem vp_grow_step_unique {B P F Y Y' : M.Domain}
    (a : VpGrowStep (M:=M) B P F Y) (b : VpGrowStep (M:=M) B P F Y') : Y=Y' := by
  obtain ⟨U,⟨α,H,p,q,r,da,Ha,pp,qq,rr,tc⟩,jh⟩ := a
  obtain ⟨U',⟨β,H',p',q',r',db,Hb,pp',qq',rr',tc'⟩,jh'⟩ := b
  obtain rfl := Z.1.eq_of_same_members α β fun i=>(da i).trans (db i).symm
  have he : H=H' := Z.1.eq_of_same_members _ _ fun u=>by
    constructor
    · intro hu
      obtain ⟨i,y,pair⟩ := Ha.1 u hu
      obtain ⟨v,vp,vH⟩ := (Hb.2 i y).mpr ((Ha.2 i y).mp ⟨u,pair,hu⟩)
      exact kpair_unique_l M Z.1 vp pair ▸ vH
    · intro hu
      obtain ⟨i,y,pair⟩ := Hb.1 u hu
      obtain ⟨v,vp,vH⟩ := (Ha.2 i y).mpr ((Hb.2 i y).mp ⟨u,pair,hu⟩)
      exact kpair_unique_l M Z.1 vp pair ▸ vH
  subst H'
  obtain rfl := kpair_unique_l M Z.1 pp pp'
  obtain rfl := kpair_unique_l M Z.1 qq qq'
  obtain rfl := kpair_unique_l M Z.1 rr rr'
  obtain rfl := tc_unique_l Z.1 tc tc'
  exact jh_step_unique_l Kπ jh jh'

theorem vp_grow_step_total {B P F a : M.Domain}
    (dom : M.IsDomainOf I a F) : ∃Y,VpGrowStep (M:=M) B P F Y := by
  obtain ⟨H,hh⟩ := ZF.exists_restriction Z I P a
  obtain ⟨p,pp⟩ := I.total F H
  obtain ⟨q,qq⟩ := I.total a B
  obtain ⟨r,rr⟩ := I.total p q
  obtain ⟨U,tu⟩ := ZF.tc_exists_l I Z r
  obtain ⟨Y,yy⟩ := jh_step_exists_l Kπ U
  exact ⟨Y,U,⟨a,H,p,q,r,dom,hh,pp,qq,rr,tu⟩,yy⟩

noncomputable def vp_grow_op : BinarySchema 2 := ⟨closedₛ[vpGrowStep_m_freeClosed _ _ _ _ rfl rfl rfl rfl] vpGrowStep_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
noncomputable def vp_grow_env (B P : M.Domain) : Env M 2 :=
  ⟨Fin.cases B (fun _=>P),fun _=>B⟩

include Z in
theorem vp_grow_op_read (B P F Y : M.Domain) :
    vp_grow_op.denote (vp_grow_env B P) F Y↔VpGrowStep (M:=M) B P F Y := by
  simp only [vp_grow_op,vp_grow_env,schema_eval,vpGrowStep_sat_l Z]
  rfl

/-- True growing-seed Jensen chart, built by native ordinal recursion.
At each stage only the restriction of the payload to the current
ordinal is inserted, never the entire top-level predicate. -/
theorem vp_growing_chart_exists (B P θ : M.Domain) (oθ : M.IsOrdinal θ) :
    ∃F,M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ := by
  let ρ := vp_grow_env B P
  have total : M.IsClassFunctionOnTransfiniteSequences I (vp_grow_op.denote ρ) := by
    rintro F ⟨a,oa,ff,fd⟩
    obtain ⟨Y,step⟩ := vp_grow_step_total Z (B:=B) (P:=P) fd
    exact ⟨Y,(vp_grow_op_read Z B P F Y).mpr step,fun Y' other=>
      vp_grow_step_unique Z ((vp_grow_op_read Z B P F Y').mp other) step⟩
  obtain ⟨F,ff,rec⟩ := ZF.recursiveSequence_exists Z I ρ vp_grow_op total oθ
  exact ⟨F,ff,fun a aθ Y aY=>by
    obtain ⟨H,hr,step⟩ := rec a aθ Y aY
    exact ⟨H,hr,(vp_grow_op_read Z B P H Y).mp step⟩⟩

#print axioms vp_growing_chart_exists
end UltimateL.RouteCol

