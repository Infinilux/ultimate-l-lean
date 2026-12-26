import UltimateL_WoodinGHWoodinWideCode
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import YesMetaZFC.SetTheory.InnerModel.OD.Minimum

/-! The local algebra must quotient *valid Boolean syntax* by its trace
on the actual sample.  A formula read in L(P,x), for arbitrary P, is
not presumed to give an infinitary Boolean code. Here the carriers and
one genuine representative per class live in HOD(p), although the actual
traces need not. The label is the least relative-OD description of any
valid hereditary-OD representative of the indicated trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhWideTraceCand / ghWideTraceCand_m (w S p σ Y c) in M using Z, K, Z.1, J :=
  ⟪ha_sat_l[false] (p,c) ∧ GhWideCode(w,S,c) ∧
    (∀ x, x ∈ Y ↔ x ∈ σ ∧ GhWideCodeRead(w,S,c,x))⟫

set_predicate GhWideTraceIndex / ghWideTraceIndex_m (w S p σ Y q) in M using Z, K, Z.1, J :=
  ⟪(∃ c, Ob_eval_d(q,p,c) ∧ GhWideTraceCand(w,S,p,σ,Y,c)) ∧
    ∀ i ∈ q, ¬ ∃ d, Ob_eval_d(i,p,d) ∧ GhWideTraceCand(w,S,p,σ,Y,d)⟫

set_predicate GhWideTraceLabels / ghWideTraceLabels_m (w S p σ B) in M using Z, K, Z.1, J :=
  ⟪∀ q, q ∈ B ↔ ∃ Y, GhWideTraceIndex(w,S,p,σ,Y,q)⟫

set_predicate GhWideTraceReps / ghWideTraceReps_m (p B L) in M using Z, K, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(L) ∧ ∀ q c, rd_entry0_sat_l(q,c,L) ↔ q ∈ B ∧ Ob_eval_d(q,p,c)⟫

include Z in
private theorem eval_ordinal {q p c : M.Domain} (h : Ob_eval_d J q p c) :
    M.IsOrdinal q := h.elim fun _ h => od_eval_ordinal_l J Z h.1

theorem gh_wide_trace_index_exists {w S p σ Y c : M.Domain} (h : GhWideTraceCand Z w S p σ Y c) :
    ∃ q, GhWideTraceIndex Z w S p σ Y q := by
  have od : Ob_d p c := oa_bracket_l.mp (ha_oa_l h.1)
  obtain ⟨q,desc⟩ := (ob_code_l J Z).mp od
  let φ : UnarySchema 5 := ⟨closedₛ .existsE (.conj
    (ob_eval_m (.bound 1) (.bound 4) .newest)
    (ghWideTraceCand_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest))⟩
  let ρ : Env M 5 := ⟨fun i => [w,S,p,σ,Y].get i,fun _ => p⟩
  have law i : φ.denote ρ i ↔ ∃ d, Ob_eval_d J i p d ∧ GhWideTraceCand Z w S p σ Y d := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      ob_eval_sat_l J Z.1,ghWideTraceCand_sat_l Z]
    rfl
  obtain ⟨a,_,yes,min⟩ := ZF.ordinal_min_l Z φ ρ (eval_ordinal Z desc) ((law q).mpr ⟨c,desc,h⟩)
  exact ⟨a,(law a).mp yes,fun i ia y => min i ia ((law i).mpr y)⟩

theorem gh_wide_trace_index_unique {w S p σ Y a b : M.Domain}
    (h : GhWideTraceIndex Z w S p σ Y a) (g : GhWideTraceIndex Z w S p σ Y b) : a = b := by
  obtain ⟨c,ac,_⟩ := h.1
  obtain ⟨d,bd,_⟩ := g.1
  rcases KP.ordinal_trichotomy_l K (eval_ordinal Z ac) (eval_ordinal Z bd) with eq|ab|ba
  · exact eq
  · exact (g.2 a ab h.1).elim
  · exact (h.2 b ba g.1).elim

theorem gh_wide_trace_label_identifies {w S p σ Y T q : M.Domain}
    (a : GhWideTraceIndex Z w S p σ Y q) (b : GhWideTraceIndex Z w S p σ T q) : Y=T := by
  obtain ⟨c,qc,_,_,law⟩ := a.1
  obtain ⟨d,qd,_,_,law'⟩ := b.1
  obtain rfl := ob_eval_unique_l J Z qc qd
  exact Z.1.eq_of_same_members _ _ fun x => (law x).trans (law' x).symm

theorem gh_wide_trace_labels {w S p σ : M.Domain}
    (ow : Ob_d p w) (os : Ob_d p S) (oσ : Ob_d p σ) :
    ∃ B, Hb_d p B ∧ GhWideTraceLabels Z w S p σ B := by
  obtainₛ P,pow := ⟪𝒫(σ)⟫
  obtainₛ A,ar := ⟪Y ∈ P | ∃ c, GhWideTraceCand(w,S,p,σ,Y,c)⟫ using J
  have all Y : M.mem Y A ↔ ∃ c, GhWideTraceCand Z w S p σ Y c := by
    refine (ar Y).trans ⟨And.right,fun ⟨c,h⟩ => ⟨(pow Y).mpr (fun x xy =>
      ((h.2.2 x).mp xy).1),c,h⟩⟩
  obtainₛ (via [gh_wide_trace_index_unique Z]) B,bi :=
    ⟪Y ∈ A ↦ q | GhWideTraceIndex(w,S,p,σ,Y,q)⟫ using J
  case total =>
    intro Y ya
    obtain ⟨c,ok⟩ := (all Y).mp ya
    exact gh_wide_trace_index_exists Z ok
  have labels : GhWideTraceLabels Z w S p σ B := by
    intro q
    constructor
    · intro qb
      obtain ⟨Y,_,hy⟩ := (bi q).mp qb
      exact ⟨Y,hy⟩
    · rintro ⟨Y,hy⟩
      obtain ⟨c,_,ok⟩ := hy.1
      exact (bi q).mpr ⟨Y,(all Y).mpr ⟨c,ok⟩,hy⟩
  let φ : UnarySchema 4 := ⟨closedₛ ghWideTraceLabels_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,S,p,σ].get i,fun _ => p⟩
  have od : Ob_d p B := by
    apply ob_closed_l Z p φ ρ (Fin.cases ow (Fin.cases os (Fin.cases (ob_parameter_l Z p)
      (Fin.cases oσ (fun i => i.elim0)))))
    intro b
    have law : φ.denote ρ b ↔ GhWideTraceLabels Z w S p σ b := by
      simp only [φ,schema_eval,ghWideTraceLabels_sat_l Z]
      rfl
    exact law.trans ⟨fun a => Z.1.eq_of_same_members _ _ fun q => (a q).trans (labels q).symm,
      fun eq => eq.symm ▸ labels⟩
  refine ⟨B,ha_of_members_l Z (oa_bracket_l.mpr od) (fun q qb => ?_),labels⟩
  obtain ⟨Y,hy⟩ := (labels q).mp qb
  obtain ⟨c,qc,_⟩ := hy.1
  exact ha_ordinal_l Z false p (eval_ordinal Z qc)

theorem gh_wide_trace_representatives {w S p σ B : M.Domain}
    (hb : Hb_d p B) (labels : GhWideTraceLabels Z w S p σ B) :
    ∃ C L, Hb_d p L ∧ M.IsSetFunctionFromTo J L B C ∧ GhWideTraceReps Z p B L := by
  have total q (qb : M.mem q B) : ∃ c, Ob_eval_d J q p c := by
    obtain ⟨Y,hy⟩ := (labels q).mp qb
    obtain ⟨c,qc,_⟩ := hy.1
    exact ⟨c,qc⟩
  obtainₛ (via [ob_eval_unique_l J Z]) C,cc := ⟪q ∈ B ↦ c | Ob_eval_d(q,p,c)⟫ using J
  obtainₛ (point) L,fn,lr := ⟪q ∈ B ↦ c ∈ C | Ob_eval_d(q,p,c)⟫ using J
  case unique => exact fun _ _ _ _ h g => ob_eval_unique_l J Z h g
  case bound => exact fun q c qb h => (cc c).mpr ⟨q,qb,h⟩
  have reps : GhWideTraceReps Z p B L := ⟨fn.1.1,lr⟩
  let φ : UnarySchema 2 := ⟨closedₛ ghWideTraceReps_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [p,B].get i,fun _ => p⟩
  have od : Ob_d p L := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p)
      (Fin.cases (oa_bracket_l.mp (ha_oa_l hb)) (fun i => i.elim0)))
    intro v
    have law : φ.denote ρ v ↔ GhWideTraceReps Z p B v := by
      simp only [φ,schema_eval,ghWideTraceReps_sat_l Z]
      rfl
    exact law.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 reps.1
      (fun q c => (h.2 q c).trans (reps.2 q c).symm),fun eq => eq.symm ▸ reps⟩
  refine ⟨C,L,ha_of_members_l Z (oa_bracket_l.mpr od) (fun t tl => ?_),fn,reps⟩
  obtain ⟨q,c,pair⟩ := fn.1.1 t tl
  obtain ⟨qb,qc⟩ := (reps.2 q c).mp ⟨t,pair,tl⟩
  obtain ⟨Y,hy⟩ := (labels q).mp qb
  obtain ⟨d,qd,hd⟩ := hy.1
  obtain rfl := ob_eval_unique_l J Z qc qd
  exact ha_kpair_l Z (ha_trans_l hb qb) hd.1 pair

#print axioms gh_wide_trace_labels
#print axioms gh_wide_trace_representatives
end UltimateL.Intro.RankMarker
