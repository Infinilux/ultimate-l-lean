import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.Filter.Countable

/-! A countably intersecting filter base makes pointwise strict comparison
of internally bounded ordinal-valued functions well-founded. This uses
internal DC, not choice in a quotient or external well-foundedness. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhRankModPoint / ghRankModPoint_m (D f g d) in M :=
  ⟪d ∈ D ∧ ∃ a b, rd_entry0_sat_l(d,a,f) ∧ rd_entry0_sat_l(d,b,g) ∧ a ∈ b⟫

set_predicate GhRankModLt / ghRankModLt_m (D U f g) in M :=
  ⟪∃ B ∈ U, ∀ d ∈ B, GhRankModPoint(D,f,g,d)⟫

private set_predicate GhRankModStep / ghRankModStep_m (D F i B) in M :=
  ⟪∃ j f g, Formula.satisfies_isSuccessor_iff(j,i) ∧ rd_entry0_sat_l(j,f,F) ∧
    rd_entry0_sat_l(i,g,F) ∧ ∀ d ∈ B, GhRankModPoint(D,f,g,d)⟫

include Z in
theorem gh_rank_mod_lt_iff_exact {D U f g : M.Domain}
    (filter : FilterZF.IsFilter_d D U) :
    GhRankModLt (M:=M) D U f g ↔
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B ↔ GhRankModPoint (M:=M) D f g d := by
  constructor
  · rintro ⟨B,bu,hit⟩
    obtainₛ A,read := ⟪d ∈ D | GhRankModPoint(D,f,g,d)⟫
    have spec d : M.mem d A ↔ GhRankModPoint (M:=M) D f g d :=
      (read d).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
    exact ⟨A,filter.2.2.1 B A bu (fun d db => (spec d).mpr (hit d db))
      (fun d da => ((spec d).mp da).1),spec⟩
  · rintro ⟨B,bu,hit⟩
    exact ⟨B,bu,fun d db => (hit d).mp db⟩

theorem gh_rank_mod_wf {w D U H T κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (edge : ∀ f g, Rd_entry_d f g T → GhRankModLt (M:=M) D U f g) :
    Wf_rel_d H T := by
  apply wf_of_no_desc_l Z dc
  intro F ff desc
  have uniq i f g (ha : Rd_entry_d i f F) (hb : Rd_entry_d i g F) :=
    (fn0_function_l K ff).1.2 i f g ha hb
  obtainₛ W,un := ⟪w ∪ U⟫
  obtainₛ G,_rel,read := ⟪i,B ∈ W | GhRankModStep(D,F,i,B)⟫ using J
  have total i (iw : M.mem i w) : ∃ B, M.mem B U ∧ Rd_entry_d i B G := by
    obtain ⟨j,su,jw⟩ := hw.1.2 i iw
    obtain ⟨f,_,jf⟩ := ff.2.1 j jw
    obtain ⟨g,_,ig⟩ := ff.2.1 i iw
    obtain ⟨B,bu,hit⟩ := edge f g (desc i j g f su ig jf)
    exact ⟨B,bu,(read i B).mpr ⟨(un i).mpr (.inl iw),(un B).mpr (.inr bu),j,f,g,su,jf,ig,hit⟩⟩
  obtain ⟨L,lf,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨d,dd,meet⟩ := cc L lf
  obtainₛ (point) h,hf,out := ⟪i ∈ w ↦ a ∈ κ |
    ∃ f, rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(d,a,f)⟫ using J
  case value =>
    intro i iw
    obtain ⟨f,fH,fi⟩ := ff.2.1 i iw
    have fn := ranks f fH
    obtain ⟨a,ak,da⟩ := fn.2.1 d dd
    refine ⟨a,ak,⟨f,fi,da⟩,?_⟩
    rintro b ⟨g,gi,db⟩
    obtain rfl := uniq i f g fi gi
    exact (fn0_function_l K fn).1.2 d a b da db
  obtain ⟨R,hR,entries⟩ := wf_membership_l Z κ
  apply wf_no_desc_l Z hw hR (fn0_of_function_l K hf)
  intro i j a b su ia jb
  obtain ⟨_,f,if',da⟩ := (out i a).mp ia
  obtain ⟨_,g,jg,db⟩ := (out j b).mp jb
  have iw := hf.input_mem_of_pairMember ia
  obtain ⟨B,_,iB⟩ := lf.2.1 i iw
  obtain ⟨_,_,j',g',f',su',jg',if'',hit⟩ := (read i B).mp (pick i B iB)
  obtain rfl := su.eq Z.1 su'
  obtain rfl := uniq i f f' if' if''
  obtain rfl := uniq j g g' jg jg'
  obtain ⟨_,b',a',db',da',lt⟩ := hit d (meet i B iw iB)
  obtain rfl := (fn0_function_l K (ranks f (ff.bound_l if').2)).1.2 d a a' da da'
  obtain rfl := (fn0_function_l K (ranks g (ff.bound_l jg).2)).1.2 d b b' db db'
  exact (entries b a).mpr ⟨hf.output_mem_of_pairMember jb,hf.output_mem_of_pairMember ia,lt⟩

theorem gh_rank_mod_relation {w D U H κ : M.Domain} (hw : M.IsOmega w)
    (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) :
    ∃ T, M.IsSetRelationOn J T H ∧ Wf_rel_d H T ∧
      (∀ f g, Rd_entry_d f g T ↔ M.mem f H ∧ M.mem g H ∧ GhRankModLt (M:=M) D U f g) := by
  obtainₛ T,rel,read := ⟪f,g ∈ H | GhRankModLt(D,U,f,g)⟫ using J
  exact ⟨T,rel,gh_rank_mod_wf Z hw dc cc ranks (fun f g fg => ((read f g).mp fg).2.2),read⟩

#print axioms gh_rank_mod_lt_iff_exact
#print axioms gh_rank_mod_wf
#print axioms gh_rank_mod_relation
end UltimateL.Intro.RankMarker
