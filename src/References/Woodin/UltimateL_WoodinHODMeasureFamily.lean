import UltimateL_WoodinHODMeasureTrace

/-! Set-presented HOD traces of ordinal-definable indexed measures.
The global measure table may contain non-HOD measures. Its entire
restriction is one actual function in HOD, not a meta-level selection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private def hi : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

set_predicate MeasureHODTrace_d / measureHODTrace_m (U V) in M :=
  ⟪∀ s, s ∈ V ↔ s ∈ U ∧ hod_sat_l(s)⟫

set_predicate MeasureHODRow_d / measureHODRow_m (F a V) in M :=
  ⟪∃ U, rd_entry0_sat_l(a,U,F) ∧ MeasureHODTrace_d(U,V)⟫

private set_predicate MeasureHODGraph_d / measureHODGraph_m (F A p) in M :=
  ⟪∃ a ∈ A, ∃ V, MeasureHODRow_d(F,a,V) ∧ kpair0_sat_l(p,a,V)⟫

include Z in
theorem od_of_hod_measure_row {A C F a U : M.Domain} (od : Od_d F) (ha : Hod_d a)
    (f : Fn0_d A C F) (row : Rd_entry_d a U F) : Od_d U := by
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  let φ : UnarySchema 2 := { code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1) }
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => a),fun _ => a⟩
  have read v : φ.denote ρ v ↔ Rd_entry_d a v F := by
    simp only [schema_eval,φ,rd_entry0_sat_l Z.1]
    rfl
  have ob : Ob_d w U := ob_closed_l Z w φ ρ
    (Fin.cases (ob_of_od_l Z w od) (fun _ => ob_of_od_l Z w (hod_od_l ha))) fun v =>
      (read v).trans ⟨fun h => (fn0_function_l (ZF.modelsKP Z) f).1.2 _ _ _ h row,
        fun eq => eq.symm ▸ row⟩
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z))).mp ob

include Z in
private theorem exact_trace_is_hod {U V : M.Domain} (od : Od_d U)
    (trace : MeasureHODTrace_d U V) : Hod_d V := by
  obtain ⟨T,read⟩ := hod_measure_trace Z od
  have eq := Z.1.eq_of_same_members V T.val (fun x => (trace x).trans (read x).symm)
  exact eq.symm ▸ T.property

include Z in
/-- Restrict all rows together. For each HOD index, the output value
in the actual HOD function is exactly the HOD part of the original
ambient measure at that index. -/
theorem hod_measure_family_trace {A : H.Domain} {C F : M.Domain}
    (od : Od_d F) (fn : Fn0_d A.val C F) :
    ∃ G B : H.Domain, Fn0_d A B G ∧
      ∀ a V : H.Domain, Rd_entry_d a V G ↔ MeasureHODRow_d F a.val V.val := by
  let a₀ := A.val
  let hZF := Z
  let hKP := ZF.modelsKP Z
  obtainₛ D, union := ⟪⋃C⟫
  obtainₛ P, power := ⟪𝒫(D)⟫
  have rowBound {a V : M.Domain} (row : MeasureHODRow_d F a V) :
      M.mem a a₀ ∧ M.mem V P := by
    obtain ⟨U,aU,trace⟩ := row
    obtain ⟨aA,uC⟩ := fn.bound_l aU
    exact ⟨aA,(power V).mpr fun s hs => (union s).mpr ⟨U,uC,((trace s).mp hs).1⟩⟩
  have vh {a V : M.Domain} (row : MeasureHODRow_d F a V) : Hod_d V := by
    obtain ⟨U,r,t⟩ := row
    have ha := hod_transitive_l A.property (fn.bound_l r).1
    exact exact_trace_is_hod Z (od_of_hod_measure_row Z od ha fn r) t
  obtainₛ (point) G,gF,read := ⟪a ∈ a₀ ↦ V ∈ P | MeasureHODRow_d(F,a,V)⟫ using J
  case total =>
    intro a aA
    obtain ⟨U,uC,aU⟩ := fn.2.1 a aA
    obtain ⟨V,trace⟩ := hod_measure_trace Z (od_of_hod_measure_row Z od
      (hod_transitive_l A.property aA) fn aU)
    have row : MeasureHODRow_d F a V.val := ⟨U,aU,trace⟩
    exact ⟨V.val,row⟩
  case unique =>
    rintro a _ V S ⟨U,aU,trace⟩ ⟨U',aU',law⟩
    have eq := (fn0_function_l hKP fn).1.2 _ _ _ aU' aU
    subst U'
    exact Z.1.eq_of_same_members V S (fun x => (trace x).trans (law x).symm)
  have row (a V : M.Domain) : Rd_entry_d a V G ↔ MeasureHODRow_d F a V :=
    (read a V).trans ⟨fun h => h.2,fun h => ⟨(rowBound h).1,h⟩⟩
  have graph (p : M.Domain) : M.mem p G ↔ MeasureHODGraph_d F a₀ p := by
    constructor
    · intro hp
      obtain ⟨a,aA,V,_,pair⟩ := (fn0_of_function_l hKP gF).1 p hp
      exact ⟨a,aA,V,(row a V).mp ⟨p,pair,hp⟩,pair⟩
    · rintro ⟨a,_,V,hit,pair⟩
      obtain ⟨q,qpair,hq⟩ := (row a V).mpr hit
      exact (kpair_unique_l M Z.1 qpair pair) ▸ hq
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  let φ : UnarySchema 2 := { code := closedₛ (Definitional.Formula.forallE
    (.iff (.mem .newest (.bound 1)) (measureHODGraph_m (.bound 2) (.bound 3) .newest))) }
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => a₀),fun _ => a₀⟩
  have reads y : φ.denote ρ y ↔ ∀ p, M.mem p y ↔ MeasureHODGraph_d F a₀ p := by
    simp only [schema_eval,φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,measureHODGraph_sat_l Z.1]
    rfl
  have ob : Ob_d w G := ob_closed_l Z w φ ρ
    (Fin.cases (ob_of_od_l Z w od) (fun _ => ob_of_od_l Z w (hod_od_l A.property))) fun y =>
      (reads y).trans ⟨fun h => Z.1.eq_of_same_members y G (fun p => (h p).trans (graph p).symm),
        fun eq => eq.symm ▸ graph⟩
  have go := (ob_ordinal_parameter_l Z (hw.isOrdinal hKP)).mp ob
  let G' : H.Domain := ⟨G,hod_of_od_members Z go (fun p hp => by
    obtain ⟨a,ha,V,r,pair⟩ := (graph p).mp hp
    exact hod_kpair Z (hod_transitive_l A.property ha) (vh r) pair)⟩
  let e := hi Z
  have pairIn (a b p : H.Domain) : KPair_d M p.val a.val b.val ↔ KPair_d H p a b := by
    transferₛ via (Subtype.val : H.Domain → M.Domain) using
      [e.inj,e.full,Z.1,(ZF.modelsKP W).1] reading kpair0_sat_l
  have edge (a b : H.Domain) : Rd_entry_d a b G' ↔ MeasureHODRow_d F a.val b.val := by
    have up : Rd_entry_d a.val b.val G ↔ Rd_entry_d a b G' := by
      transferₛ via (Subtype.val : H.Domain → M.Domain) using
        [e.inj,e.full,Z.1,(ZF.modelsKP W).1] reading rd_entry0_sat_l
    exact up.symm.trans (row a.val b.val)
  have func : H.IsSetFunction I G' := by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨a,ha,V,r,pair⟩ := (graph p.val).mp hp
      exact ⟨⟨a,hod_transitive_l A.property ha⟩,⟨V,vh r⟩,(pairIn _ _ _).mp pair⟩
    · intro a b c ab ac
      exact Subtype.ext (gF.1.2 a.val b.val c.val
        ((row _ _).mpr ((edge a b).mp ab)) ((row _ _).mpr ((edge a c).mp ac)))
  have dom : H.IsDomainOf I A G' := by
    intro a
    refine ⟨?_,fun ⟨b,ab⟩ => (rowBound ((edge a b).mp ab)).1⟩
    intro aA
    obtain ⟨V,_,aV⟩ := gF.2.2 a.val aA
    have r := (row a.val V).mp aV
    exact ⟨⟨V,vh r⟩,(edge _ _).mpr r⟩
  have hZF := W
  obtainₛ B, ran := ⟪ranₛ(G')⟫ via func, dom
  have fn' : H.IsSetFunctionFromTo I G' A B := ⟨func,dom,fun a aA => by
    obtain ⟨b,ab⟩ := (dom a).mp aA
    exact ⟨b,(ran b).mpr ⟨a,ab⟩,ab⟩⟩
  exact ⟨G',B,fn0_of_function_l (ZF.modelsKP W) fn',edge⟩

#print axioms od_of_hod_measure_row
#print axioms hod_measure_family_trace
end UltimateL.Intro.RankMarker
