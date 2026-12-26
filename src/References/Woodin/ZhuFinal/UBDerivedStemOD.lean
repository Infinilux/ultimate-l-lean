import UBDerivedGroundOD
import ColumnVpHODPreserve
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate VpPrefixFormula / vpPrefixFormula_m (g n s) in M :=
  ⟪∀ p,p ∈ s ↔ p ∈ g ∧ ∃ i ∈ n,∃ k,kpair0_sat_l(p,i,k)⟫

include Z in
theorem vp_prefix_ob {T g n s X W : M.Domain}
    (go : Ob_d T g) (no : M.IsOrdinal n)
    (sf : M.IsSetFunctionFromTo J s n X)
    (gf : M.IsSetFunctionFromTo J g W X)
    (sub : M.MemberSubset s g) : Ob_d T s := by
  have read : VpPrefixFormula (M:=M) g n s := by
    intro p
    constructor
    · intro ps
      obtain ⟨i,k,pair⟩ := sf.1.1 p ps
      exact ⟨sub p ps,i,sf.input_mem_of_pairMember ⟨p,pair,ps⟩,k,pair⟩
    · rintro ⟨pg,i,in',k,pair⟩
      obtain ⟨r,rx,ir⟩ := sf.2.2 i in'
      obtain ⟨q,qr,qs⟩ := ir
      have rk := gf.1.2 i r k ⟨q,qr,sub q qs⟩ ⟨p,pair,pg⟩
      exact kpair_unique_l M Z.1 (rk ▸ qr) pair ▸ qs
  let φ : UnarySchema 2 := ⟨closedₛ vpPrefixFormula_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[g,n].get i,fun _=>T⟩
  apply ob_closed_l Z T φ ρ (Fin.cases go (Fin.cases (ob_ordinal_l Z T no) (fun i=>i.elim0)))
  intro a
  have hit : φ.denote ρ a ↔ VpPrefixFormula (M:=M) g n a := by
    simp only [φ,schema_eval,vpPrefixFormula_sat_l Z.1]
    rfl
  exact hit.trans ⟨fun h=>Z.1.eq_of_same_members a s fun p=>(h p).trans (read p).symm,
    fun eq=>eq.symm ▸ read⟩

include Z in
/-- The finite accepted stem is definable from the single actual
degree sequence and its ordinal length. Thus all local parameters
and the one eventual HOD parameter can be exchanged, not just
model-theoretically compared by a varying parameter for each real. -/
theorem vp_stem_parameters {O s g n X W T p q : M.Domain}
    (base : KPair_d M T O g) (loc : KPair_d M p O s)
    (lift : KPair_d M q p g)
    (no : M.IsOrdinal n) (sf : M.IsSetFunctionFromTo J s n X)
    (gf : M.IsSetFunctionFromTo J g W X)
    (sub : M.MemberSubset s g) :
    Ob_d T p ∧ Ob_d T q ∧ Ob_d q T := by
  obtain ⟨oo,go⟩ := ordered_pair_ob Z base
  have so := vp_prefix_ob Z go no sf gf sub
  have po := ob_pair_l Z T oo so loc
  have qo := ob_pair_l Z T po go lift
  obtain ⟨pq,gq⟩ := ordered_pair_ob Z lift
  have Oq := (ob_pair_components_l Z q pq loc).1
  exact ⟨po,qo,ob_pair_l Z q Oq gq base⟩

#print axioms vp_prefix_ob
#print axioms vp_stem_parameters
end UltimateL.HODSeat.RelativeDegree.Vopenka
