import ColumnVpHODODTheta
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpNormRow / vpNormRow_m (p d α F) in M using Z,I,Z.1 :=
  ⟪((∀x,x∉α)∧(∀x,x∉F))∨
    (∃o∈α,∃C,VpSurjectionSet(d,α,C)∧VpLeastObIn(C,p,F))⟫
set_predicate VpNormTable / vpNormTable_m (p d θ A) in M using Z,I,Z.1 :=
  ⟪(∀q∈A,∃α F,kpair0_sat_l(q,α,F))∧∀α F,rd_entry0_sat_l(α,F,A)↔α∈θ∧VpNormRow(p,d,α,F)⟫

theorem vp_norm_row_unique {p d α F G : M.Domain}
    (a : VpNormRow Z p d α F) (b : VpNormRow Z p d α G) : F=G := by
  rcases a with ⟨emp,fe⟩|⟨o,oa,C,cs,fmin⟩
  · rcases b with ⟨_,ge⟩|⟨o,oa,_,_,_⟩
    · exact Z.1.eq_of_same_members _ _ fun x=>⟨fun h=>(fe x h).elim,fun h=>(ge x h).elim⟩
    · exact (emp o oa).elim
  · rcases b with ⟨emp,_⟩|⟨o',oa',D,ds,gmin⟩
    · exact (emp o oa).elim
    · obtain rfl := Z.1.eq_of_same_members C D fun f=>(cs f).trans (ds f).symm
      exact vp_least_ob_in_unique Z fmin gmin

theorem vp_norm_table_unique {p d θ A B : M.Domain}
    (a : VpNormTable Z p d θ A) (b : VpNormTable Z p d θ B) : A=B := by
  apply Z.1.eq_of_same_members
  intro q
  constructor
  · intro qa
    obtain ⟨α,F,pair⟩ := a.1 q qa
    obtain ⟨t,tp,tb⟩ := (b.2 α F).mpr ((a.2 α F).mp ⟨q,pair,qa⟩)
    exact kpair_unique_l M Z.1 tp pair ▸ tb
  · intro qb
    obtain ⟨α,F,pair⟩ := b.1 q qb
    obtain ⟨t,tp,ta⟩ := (a.2 α F).mpr ((b.2 α F).mp ⟨q,pair,qb⟩)
    exact kpair_unique_l M Z.1 tp pair ▸ ta

theorem vp_norm_table_exists {p d θ : M.Domain}
    (oθ : M.IsOrdinal θ) (hit : ∀α,M.mem α θ→(∃o,M.mem o α)→
      ∃F,M.IsSetFunctionFromTo I F d α∧M.IsSetSurjectiveOnto I F d α∧Ob_d p F) :
    ∃A V,M.IsSetFunctionFromTo I A θ V∧VpNormTable Z p d θ A∧
      ∀α F,Rd_entry_d α F A→(∃o,M.mem o α)→
        M.IsSetFunctionFromTo I F d α∧M.IsSetSurjectiveOnto I F d α∧Ob_d p F := by
  obtainₛ X,xr := ⟪d × θ⟫ using I
  obtainₛ V,vr := ⟪𝒫(X)⟫
  obtainₛ (point) A,af,ar := ⟪α∈θ ↦ F∈V | VpNormRow(p,d,α,F)⟫ using I
  case value =>
    intro α aθ
    by_cases ne : ∃o,M.mem o α
    · obtain ⟨F,ff,fo,od⟩ := hit α aθ ne
      obtain ⟨C,cs⟩ := vp_surjection_set_exists Z (d:=d) (a:=α)
      obtain ⟨G,gmin⟩ := vp_least_ob_in_exists Z ⟨F,(cs F).mpr ⟨ff,fo⟩,od⟩
      have gf := ((cs G).mp gmin.1).1
      have sub : M.MemberSubset G X := by
        intro q qg
        obtain ⟨x,xd,y,ya,pair⟩ := (fn0_of_function_l K gf).1 q qg
        exact (xr q).mpr ⟨x,xd,y,oθ.transitive α aθ y ya,pair⟩
      obtain ⟨o,oa⟩ := ne
      have row : VpNormRow Z p d α G := .inr ⟨o,oa,C,cs,gmin⟩
      exact ⟨G,(vr G).mpr sub,row,fun G' other=>vp_norm_row_unique Z row other⟩
    · obtain ⟨F,ef⟩ := KP.exists_empty K
      have row : VpNormRow Z p d α F := .inl ⟨fun o oa=>ne ⟨o,oa⟩,ef⟩
      exact ⟨F,(vr F).mpr (fun q qf=>(ef q qf).elim),row,fun G other=>vp_norm_row_unique Z row other⟩
  refine ⟨A,V,af,⟨af.1.1,ar⟩,?_⟩
  intro α F aF ne
  rcases ((ar α F).mp aF).2 with ⟨emp,_⟩|⟨o,oa,C,cs,fmin⟩
  · obtain ⟨o,oa⟩ := ne
    exact (emp o oa).elim
  · obtain ⟨fC,q,code,least⟩ := fmin
    exact ⟨((cs F).mp fC).1,((cs F).mp fC).2,(ob_code_l I Z).mpr ⟨q,code⟩⟩

theorem vp_norm_table_od {p d θ A : M.Domain}
    (table : VpNormTable Z p d θ A) (oθ : M.IsOrdinal θ) (do' : Ob_d p d) : Ob_d p A := by
  let φ : UnarySchema 3 := ⟨closedₛ vpNormTable_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[p,d,θ].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p) (Fin.cases do' (Fin.cases (ob_ordinal_l Z p oθ) (fun i=>i.elim0))))
  intro B
  have read : φ.denote ρ B↔VpNormTable Z p d θ B := by
    simp only [φ,schema_eval,vpNormTable_sat_l Z]; rfl
  exact read.trans ⟨fun h=>vp_norm_table_unique Z h table,fun eq=>eq.symm ▸ table⟩

#print axioms vp_norm_table_exists
#print axioms vp_norm_table_od
end UltimateL.RouteCol

