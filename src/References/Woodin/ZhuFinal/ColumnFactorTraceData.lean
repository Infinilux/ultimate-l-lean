import ColumnFactorLocalLa0
import UBMaximalTraceCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate FactorTraceValue / factorTraceValue_m (S R A c o x a) in M :=
  ⟪(RelLe(S,c,x) ∧ ∀ y,y ∈ a ↔ y ∈ A ∧ y ∈ R ∧ RelLe(S,y,x)) ∨
    (¬ RelLe(S,c,x) ∧ a=o)⟫

set_predicate FactorTraceData / factorTraceData_m (S R A c o α x p) in M using K,Z.1 :=
  ⟪∃ t a b z U u, kpair0_sat_l(p,t,z) ∧ kpair0_sat_l(z,a,b) ∧
    pair0_sat_l(u,S,x) ∧ tc_sat_l(u,U) ∧ la_sat_l(U,p) ∧
    FactorFiniteSeed(S,x,α,t) ∧ FactorTraceValue(S,R,A,c,o,x,a) ∧ la0_sat_l(t,b,a)⟫

include Z in
theorem factor_trace_data_exists {w R S A c o α x : M.Domain}
    (real : Baire_d J w R)
    (oa : M.IsOrdinal α) (ws : M.MemberSubset w α) (ss : M.MemberSubset S α)
    (oe : ∀ y,¬ M.mem y o) (xr : M.mem x R)
    (capture : ∀ U d a,RelLe S c x → Seed (M:=M) S x U → RelDegree R S x d →
      (∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d U a) :
    ∃ p,FactorTraceData (M:=M) S R A c o α x p := by
  obtain ⟨U,seed⟩ := seed_exists Z S x
  obtain ⟨a,aU,av⟩ : ∃ a,La_d U a ∧ FactorTraceValue (M:=M) S R A c o x a := by
    by_cases cx : RelLe S c x
    · obtain ⟨d,deg⟩ := relative_degree Z R S x
      obtainₛ a,ar := ⟪y ∈ A | y ∈ d⟫
      refine ⟨a,capture U d a cx seed deg ar,.inl ⟨cx,?_⟩⟩
      intro y
      exact (ar y).trans (and_congr_right (fun _=>deg y))
    · exact ⟨o,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members oe),
        .inr ⟨cx,fun _=>Iff.rfl⟩⟩
  obtain ⟨t,ts⟩ := finite_seed_exists Z S x α
  have tt := finite_seed_transitive Z (fn0_of_function_l K ((real.2 x).mp xr)) oa ws ss ts
  have tu := finite_seed_in_relative Z seed oa ts
  obtain ⟨b,bu,ba⟩ := finite_seed_local_la0 Z seed oa ts tt aU
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let aa : N.Domain := ⟨a,aU⟩
  let bb : N.Domain := ⟨b,bu⟩
  let t₀ : N.Domain := ⟨t,tu⟩
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨z,zp⟩ := I.total aa bb
  obtain ⟨p,pz⟩ := I.total t₀ z
  obtain ⟨u,up,tc⟩ := seed
  exact ⟨p.val,t,a,b,z.val,U,u,image_kpair_l e.map e.full pz,image_kpair_l e.map e.full zp,up,tc,
    p.property,ts,av,ba⟩
#print axioms factor_trace_data_exists
end UltimateL.RouteCol
