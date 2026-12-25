import UltimateL_WoodinKWFibreForce

/-! Force rows are determined by (P,O,b,τ,X,I); the deciding upper part
and the actual generic are not inputs to the definition of this table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 360000
open LargeCardinal Pmax

set_predicate GhKWFibreTable / ghKWFibreTable_m (P O b t X I H) in M using Z, Z.1 :=
  ⟪(∃ B, Fn0_d(I,B,H)) ∧ ∀ i C, rd_entry0_sat_l(i,C,H) ↔ i ∈ I ∧ GhKWFibreRow(P,O,b,t,X,i,C)⟫

include Z in
theorem gh_kw_fibre_table (P O b t X I : M.Domain) :
    ∃ H, GhKWFibreTable (M:=M) P O b t X I H := by
  obtainₛ B,pow := ⟪𝒫(P)⟫
  obtainₛ (point) H,hf,hr := ⟪i∈I ↦ C∈B | GhKWFibreRow(P,O,b,t,X,i,C)⟫ using J
  case value =>
    intro i _
    obtainₛ C,read := ⟪p∈P | ∃ u a, check_sat_l(b,X,u) ∧ check_sat_l(b,i,a) ∧
      ghKWForceBit_sat_l(P,O,t,u,a,p)⟫
    exact ⟨C,(pow C).mpr (fun p pc => ((read p).mp pc).1),read,fun C' read' =>
      Z.1.eq_of_same_members C C' fun p => (read p).trans (read' p).symm⟩
  exact ⟨H,⟨B,fn0_of_function_l K hf⟩,hr⟩

include Z in
theorem gh_kw_fibre_table_od {q P O b t X I H : M.Domain}
    (pod : Ob_d q P) (ood : Ob_d q O) (bod : Ob_d q b) (tod : Ob_d q t)
    (xod : Ob_d q X) (iod : Ob_d q I) (table : GhKWFibreTable (M:=M) P O b t X I H) :
    Ob_d q H := by
  let φ : UnarySchema 6 := ⟨closedₛ ghKWFibreTable_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun j => [P,O,b,t,X,I].get j,fun _ => P⟩
  apply ob_closed_l Z q φ ρ (Fin.cases pod (Fin.cases ood (Fin.cases bod (Fin.cases tod
    (Fin.cases xod (Fin.cases iod (fun j => j.elim0)))))))
  intro H'
  have rd : φ.denote ρ H' ↔ GhKWFibreTable (M:=M) P O b t X I H' := by
    simp only [φ,schema_eval,ghKWFibreTable_sat_l Z]
    rfl
  refine rd.trans ⟨?_,fun e => e.symm ▸ table⟩
  intro table'
  obtain ⟨_,hf⟩ := table.1
  obtain ⟨_,hf'⟩ := table'.1
  apply hf'.ext_l Z.1 hf
  intro i ii
  obtain ⟨C,_,ic⟩ := hf.2.1 i ii
  exact ⟨C,(table'.2 i C).mpr ((table.2 i C).mp ic),ic⟩

#print axioms gh_kw_fibre_table
#print axioms gh_kw_fibre_table_od
end UltimateL.Intro.RankMarker
