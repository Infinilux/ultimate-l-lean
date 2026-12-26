import ColumnPresentedBisimulationFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def VpDiagram (η D E B L C F : M.Domain) : Prop :=
  (∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)∧
  (∀i j,Rd_entry_d i j L↔M.mem i B∧M.mem j B∧Rd_entry_d i j E)∧
  Wc_iso_d B L C F

def vpValidGraph : VpSmall 0 2 := .and graphWF vpGraphExt

theorem vp_valid_graph_iff {η P X D E : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P) :
    vpValidGraph.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)↔
      ∃B L C F,VpDiagram η D E B L C F := by
  obtainₛ B,diag := ⟪i∈η | rd_entry0_sat_l(i,i,D)⟫
  obtainₛ L,_rel,edge := ⟪i,j∈B | rd_entry0_sat_l(i,j,E)⟫ using I
  change (graphWF.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)∧
    vpGraphExt.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i))↔_
  rw [graphWF_native,graphWF_exact Z prod pow diag edge,vp_graph_ext_native diag edge]
  constructor
  · rintro ⟨wf,ext⟩
    obtain ⟨C,F,iso⟩ := (show ∃ C F,Wc_iso_d B L C F from by
      obtain ⟨C,F,wc⟩ := wc_map_exists_l Z wf
      exact ⟨C,F,wc.iso_l Z ext⟩)
    exact ⟨B,L,C,F,diag,edge,iso⟩
  · rintro ⟨B',L',C,F,field,edges,iso⟩
    have eq := Z.1.eq_of_same_members B' B (fun i=>(field i).trans (diag i).symm)
    subst B'
    have w : Wc_iso_d B L C F := ⟨iso.transitive,iso.function,iso.onto,iso.injective,
      fun i ib j jb x xc y yc ix jy=>(edge i j).trans
        ((edges i j).symm.trans (iso.member _ ib _ jb _ xc _ yc ix jy))⟩
    exact ⟨w.well_founded_l K,w.extensional_l Z.1⟩

/- Every actual transitive set of size at most the ordinal alphabet
has a genuine pair of valid relation codes, with its actual inverse
collapse and literal values. No uniform selection of codes is made. -/
set_option maxHeartbeats 2000000 in
theorem vp_diagram_exists {η P X C : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (ct : M.TransitiveSet C) (small : M.CardinalLessOrEqual I C η) :
    ∃D E B L F,M.mem D X∧M.mem E X∧VpDiagram η D E B L C F := by
  obtain ⟨H,hi⟩ := small
  obtainₛ B,bl := ⟪i∈η | ∃x∈C,rd_entry0_sat_l(x,i,H)⟫
  obtainₛ (point) F,ff,fr := ⟪i∈B ↦ x∈C | rd_entry0_sat_l(x,i,H)⟫ using I
  case value =>
    intro i ib
    obtain ⟨_,x,xc,xi⟩ := (bl i).mp ib
    exact ⟨x,xc,xi,fun y yi=>hi.2 _ _ _ xi yi⟩
  have fo : M.IsSetSurjectiveOnto I F B C := by
    intro x xc
    obtain ⟨i,ih,xi⟩ := hi.1.2.2 x xc
    have ib := (bl i).mpr ⟨ih,x,xc,xi⟩
    exact ⟨i,ib,(fr _ _).mpr ⟨ib,xi⟩⟩
  obtainₛ D,dd,diag := ⟪i,j∈η | i∈B∧i=j⟫ using I
  have field i : M.mem i B↔M.mem i η∧Rd_entry_d i i D := by
    exact ⟨fun h=>⟨((bl i).mp h).1,(diag _ _).mpr ⟨((bl i).mp h).1,((bl i).mp h).1,h,rfl⟩⟩,
      fun h=>((diag _ _).mp h.2).2.2.1⟩
  obtainₛ E,ee,edge := ⟪i,j∈η | i∈B∧j∈B∧∃x∈C,∃y∈C,rd_entry0_sat_l(i,x,F)∧rd_entry0_sat_l(j,y,F)∧x∈y⟫ using I
  have efield i j : Rd_entry_d i j E↔M.mem i B∧M.mem j B∧Rd_entry_d i j E := by
    refine ⟨fun h=>⟨((edge _ _).mp h).2.2.1,((edge _ _).mp h).2.2.2.1,h⟩,fun h=>h.2.2⟩
  have relmem (A : M.Domain) (h : M.IsSetRelationOn I A η) : M.mem A X := (pow A).mpr (fun z za=>by
    obtain ⟨i,j,ij⟩ := h.1 z za
    obtain ⟨ih,jh⟩ := h.2 i j ⟨z,ij,za⟩
    exact (prod z).mpr ⟨i,ih,j,jh,ij⟩)
  refine ⟨D,E,B,E,F,relmem _ dd,relmem _ ee,field,efield,?_⟩
  refine ⟨ct,fn0_of_function_l K ff,fo,?_,?_⟩
  · intro i ib j jb x xc ix jx
    exact hi.1.1.2 _ _ _ ((fr _ _).mp ix).2 ((fr _ _).mp jx).2
  · intro i ib j jb x xc y yc ix jy
    constructor
    · intro ij
      obtain ⟨_,_,_,_,x',_,y',_,ix',jy',xy⟩ := (edge _ _).mp ij
      obtain rfl := ff.1.2 _ _ _ ix ix'
      obtain rfl := ff.1.2 _ _ _ jy jy'
      exact xy
    · intro xy
      exact (edge _ _).mpr ⟨((field i).mp ib).1,((field j).mp jb).1,ib,jb,x,xc,y,yc,ix,jy,xy⟩
#print axioms vp_valid_graph_iff
#print axioms vp_diagram_exists
end UltimateL.RouteCol
