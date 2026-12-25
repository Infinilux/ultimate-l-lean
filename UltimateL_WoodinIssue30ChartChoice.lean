import UltimateL_WoodinIssue30PossibleChart
/-!
# Issue 30: fixed choice from a possible marked chart, arbitrary model

All input clauses live in the original object language; no external
well-foundedness, standardness or countability is assumed. The graph
syntax for the pointed order, address, marked index and initial
comparison has been fixed; only the finite-run program ψ remains
parametric.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

open Relative

variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ

set_predicate Issue30ChartInput / issue30ChartInput_m (a:6) bound in M using Z, I, Z.1 :=
  ⟪Issue30Order[σ] (a[0] ,a[1] ) ∧ a[2] ∈ a[0] ∧
    (∀ y ∈ a[5] , y ∈ a[4] ) ∧ Issue30Can[ψ] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ) ∧
    ∃ w L, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
      Issue30Dense[ψ] (w,L,a[4] ,a[0] )⟫

set_predicate Issue30ChartOutput / issue30ChartOutput_m (a:6) bound in M using (Extensional M) :=
  ⟪∃ q ∈ a[0] , entry_sat_l(q,a[2] ,a[1] ) ∧
    Issue30ForcesPosition[issue30MarkSchema,addr] (a[0] ,a[1] ,q,a[3] ,a[4] ,a[5] )⟫

theorem issue30_chart_position {w L P V p S R D : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (sub : M.MemberSubset D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (can : Issue30Can ψ P V p S R D) :
    ∃ q, M.mem q P ∧ Entry_d M q p V ∧
      Issue30ForcesPosition issue30MarkSchema addr P V q S R D := by
  let a : Env M 6 := ⟨fun i => [P,V,p,S,R,D].get i,fun _ => S⟩
  have start := (issue30ChartInput_sat_l Z ψ a).mpr ⟨order,hp,sub,can,w,L,hw,space,dense⟩
  change Issue30ChartOutput ψ a.bound
  apply (issue30ChartOutput_sat_l ψ Z.1 a).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF)
    (issue30ChartInput_m ψ) (issue30ChartOutput_m ψ)
    (issue30ChartInput_m_freeClosed _) (issue30ChartOutput_m_freeClosed _) _ Z a start
  intro N ZN e onto r prem
  obtain ⟨ord,hp',sub',possible,u,T,hu,fs,d⟩ := (issue30ChartInput_sat_l ZN ψ r).mp prem
  exact (issue30ChartOutput_sat_l ψ ZN.1 r).mpr
    (issue30_chart_decides_position ZN ψ ⟨e,onto⟩ hu fs sub' ord hp' d possible)

noncomputable def issue30LiteralRead : UnarySchema 5 :=
  issue30ReadSchema σ (issue30PositionSchema issue30MarkSchema addr)

theorem issue30_chart_choice {w L P V p S R D x f g : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w L)
    (sub : M.MemberSubset D R) (yes : GhFixedGoal (M:=M) x f g D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (can : Issue30Can ψ P V p S R D) :
    ∃ q ξ B, M.mem q P ∧ Entry_d M q p V ∧
      Issue30Psi Z σ (issue30PositionSchema issue30MarkSchema addr) q S x f g ξ B ∧
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R ∧
      Issue30Exact (issue30LiteralRead ψ) (issue30Args q S x f g) w B := by
  obtain ⟨r,hr,rp,pos⟩ := issue30_chart_position Z ψ real.1 space sub order hp dense can
  obtain ⟨q,ξ,B,hq,qr,good⟩ :=
    issue30_choose_at_condition Z σ issue30MarkSchema addr order hr real sub yes pos
  exact ⟨q,ξ,B,hq,order.1.trans q r p hq hr hp qr rp,good⟩

#print axioms issue30_chart_position
#print axioms issue30_chart_choice
end UltimateL.Intro.WeakCollapse
