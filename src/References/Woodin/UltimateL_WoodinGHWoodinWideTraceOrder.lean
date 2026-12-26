import UltimateL_WoodinGHWoodinWideLabels

/-! Local conditions, represented without bringing the sample into HOD:
the carrier, relation and representative table are hereditary OD in the
fixed parameter; their semantics is exact on the ambient sample. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000
variable {w S p σ B L : M.Domain}

set_predicate GhWideAt / ghWideAt_m (w S L q x) in M using Z, K, Z.1, J :=
  ⟪∃ c, rd_entry0_sat_l(q,c,L) ∧ GhWideCodeRead(w,S,c,x)⟫
set_predicate GhWideIncl / ghWideIncl_m (w S σ L q t) in M using Z, K, Z.1, J :=
  ⟪∀ x ∈ σ, GhWideAt(w,S,L,q,x) → GhWideAt(w,S,L,t,x)⟫
set_predicate GhWideOrderLaw / ghWideOrderLaw_m (w S σ B L O) in M using Z, K, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(O) ∧ ∀ q t, rd_entry0_sat_l(q,t,O) ↔
    q ∈ B ∧ t ∈ B ∧ GhWideIncl(w,S,σ,L,q,t)⟫

theorem gh_wide_label_read (labels : GhWideTraceLabels Z w S p σ B) (reps : GhWideTraceReps Z p B L)
    {q : M.Domain} (qb : M.mem q B) :
    ∃ Y c, GhWideTraceIndex Z w S p σ Y q ∧ Rd_entry_d q c L ∧ Hb_d p c ∧ GhWideCode Z w S c ∧
      (∀ x, M.mem x Y ↔ M.mem x σ ∧ GhWideAt Z w S L q x) ∧
      ∀ x, GhWideAt Z w S L q x ↔ GhWideCodeRead Z w S c x := by
  obtain ⟨Y,hy⟩ := (labels q).mp qb
  obtain ⟨c,qc,hb,ok,law⟩ := hy.1
  have hit := (reps.2 q c).mpr ⟨qb,qc⟩
  have iff' x : GhWideAt Z w S L q x ↔ GhWideCodeRead Z w S c x :=
    ⟨fun ⟨d,qd,yes⟩ => ob_eval_unique_l J Z ((reps.2 q d).mp qd).2 qc ▸ yes,fun yes => ⟨c,hit,yes⟩⟩
  exact ⟨Y,c,hy,hit,hb,ok,fun x => (law x).trans (and_congr_right fun _ => (iff' x).symm),iff'⟩

theorem gh_wide_class_of_valid_code (labels : GhWideTraceLabels Z w S p σ B)
    (reps : GhWideTraceReps Z p B L) {c : M.Domain} (hc : Hb_d p c) (ok : GhWideCode Z w S c) :
    ∃ q, M.mem q B ∧ ∀ x, M.mem x σ → (GhWideAt Z w S L q x ↔ GhWideCodeRead Z w S c x) := by
  obtainₛ Y,read := ⟪x ∈ σ | GhWideCodeRead(w,S,c,x)⟫ using J
  obtain ⟨q,hy⟩ := gh_wide_trace_index_exists Z (show GhWideTraceCand Z w S p σ Y c from ⟨hc,ok,read⟩)
  have qb := (labels q).mpr ⟨Y,hy⟩
  obtain ⟨Y',_,hy',_,_,_,law,_⟩ := gh_wide_label_read Z labels reps qb
  obtain rfl := gh_wide_trace_label_identifies Z hy hy'
  exact ⟨q,qb,fun x xs => ((law x).trans (and_iff_right xs)).symm.trans ((read x).trans (and_iff_right xs))⟩

theorem gh_wide_label_ext (labels : GhWideTraceLabels Z w S p σ B) (reps : GhWideTraceReps Z p B L)
    {q t : M.Domain} (qb : M.mem q B) (tb : M.mem t B)
    (same : ∀ x, M.mem x σ → (GhWideAt Z w S L q x ↔ GhWideAt Z w S L t x)) : q=t := by
  obtain ⟨Y,_,qy,_,_,_,law,_⟩ := gh_wide_label_read Z labels reps qb
  obtain ⟨T,_,tt,_,_,_,law',_⟩ := gh_wide_label_read Z labels reps tb
  have eq := Z.1.eq_of_same_members Y T fun x =>
    (law x).trans ((and_congr_right (fun xs => same x xs)).trans (law' x).symm)
  exact gh_wide_trace_index_unique Z (eq ▸ qy) tt

theorem gh_wide_local_order (ow : Ob_d p w) (os : Ob_d p S) (oσ : Ob_d p σ)
    (hb : Hb_d p B) (hl : Hb_d p L) :
    ∃ O, Hb_d p O ∧ GhWideOrderLaw Z w S σ B L O := by
  obtainₛ O,rel,read := ⟪q,t ∈ B | GhWideIncl(w,S,σ,L,q,t)⟫ using J
  have law : GhWideOrderLaw Z w S σ B L O := ⟨rel.1,read⟩
  let φ : UnarySchema 5 := ⟨closedₛ ghWideOrderLaw_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [w,S,σ,B,L].get i,fun _ => p⟩
  have od : Ob_d p O := by
    apply ob_closed_l Z p φ ρ (Fin.cases ow (Fin.cases os (Fin.cases oσ
      (Fin.cases (oa_bracket_l.mp (ha_oa_l hb)) (Fin.cases (oa_bracket_l.mp (ha_oa_l hl)) (fun i => i.elim0))))))
    intro v
    have iff' : φ.denote ρ v ↔ GhWideOrderLaw Z w S σ B L v := by
      simp only [φ,schema_eval,ghWideOrderLaw_sat_l Z]
      rfl
    exact iff'.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 law.1
      (fun q t => (h.2 q t).trans (law.2 q t).symm),fun eq => eq.symm ▸ law⟩
  refine ⟨O,ha_of_members_l Z (oa_bracket_l.mpr od) (fun u uo => ?_),law⟩
  obtain ⟨q,t,pair⟩ := law.1 u uo
  obtain ⟨qb,tb,_⟩ := (law.2 q t).mp ⟨u,pair,uo⟩
  exact ha_kpair_l Z (ha_trans_l hb qb) (ha_trans_l hb tb) pair

#print axioms gh_wide_class_of_valid_code
#print axioms gh_wide_label_ext
#print axioms gh_wide_local_order
end UltimateL.Intro.RankMarker
