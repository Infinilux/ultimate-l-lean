import UltimateL_WoodinHODMeasureCoherence
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

/-! A strongly homogeneous system has one measure for each finite
natural-number word. Its actual HOD range is therefore a countable
complete pool for the repository's forcing-complement construction.
No countability of the ordinal witness alphabet is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z in
/-- The same HOD graph still reads the original finite-word-indexed
measures, now with its exact countable complete range as codomain.
This discharges the countability and row-completeness parameters of
`rq_forcing_complements_l`, not its measured projection hypothesis. -/
theorem hod_countable_complete_measure_pool {w p k A : H.Domain} {C F : M.Domain}
    (hw : H.IsOmega w) (space : Fseq_space_d I w w A)
    (od : Od_d F) (fn : Fn0_d A.val C F)
    (measures : ∀ s U, Rd_entry_d s U F → ∃ n X, M.mem n w.val ∧
      Rq_words_d n p.val X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U) :
    ∃ G B : H.Domain, Fn0_d A B G ∧
      (∀ a U : H.Domain, Rd_entry_d a U G ↔ MeasureHODRow_d F a.val U.val) ∧
      H.CardinalLessOrEqual I B w ∧ Rq_complete_pool_d w p k B := by
  let hZF := W
  let kp := ZF.modelsKP W
  obtain ⟨G,R,fg,read⟩ := hod_measure_family_trace Z od fn
  have fG := fn0_function_l kp fg
  obtainₛ B, range := ⟪ranₛ(G)⟫ via fG
  have fB : H.IsSetFunctionFromTo I G A B :=
    ⟨fG.1,fG.2.1,fun a ha => (fG.2.2 a ha).imp fun U h =>
      ⟨(range U).mpr ⟨a,h.2⟩,h.2⟩⟩
  have onto : H.IsSetSurjectiveOnto I G A B := fun U hU =>
    ((range U).mp hU).imp fun s hs => ⟨fB.input_mem_of_pairMember hs,hs⟩
  obtain ⟨i,number⟩ := gs_number_exists_l I W hw space
  have bound : H.CardinalLessOrEqual I B w :=
    ZF.ordinal_image_bound_l I W (hw.isOrdinal kp) ⟨i,number.function⟩ fB onto
  refine ⟨G,B,fn0_of_function_l kp fB,read,bound,fun U hU => ?_⟩
  obtain ⟨s,sU⟩ := (range U).mp hU
  obtain ⟨u,su,ut⟩ := (read s U).mp sU
  obtain ⟨m,X,mw,xw,ul,cl⟩ := measures s.val u su
  let n : H.Domain := ⟨m,hod_transitive_l w.property mw⟩
  obtain ⟨Y,yw,yo⟩ := hod_paired_finite_words Z (p := p) (n := n) hw mw
  have eq := Z.1.eq_of_same_members X Y.val (fun x => (xw x).trans (yo x).symm)
  subst X
  have odU := od_of_hod_measure_row Z od s.property fn su
  obtain ⟨V,vt,vm,vc⟩ := hod_complete_ultrafilter_trace Z odU ul cl
  have same : U = V := Subtype.ext (Z.1.eq_of_same_members U.val V.val
    (fun x => (ut x).trans (vt x).symm))
  subst V
  exact ⟨n,Y,mw,yw,vm,vc⟩

#print axioms hod_countable_complete_measure_pool
end UltimateL.Intro.RankMarker
