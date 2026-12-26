import UltimateL_WoodinGHWoodinWideTraceOrder
import UltimateL_WoodinGHWoodinWideAbsolute
import YesMetaZFC.SetTheory.Descriptive.Borel.Universe

/-! The local Boolean algebra contains a canonical ground-model name for
each basic cylinder. The table is hereditary OD in the *same* parameter;
the sample, and the reals in the sample, need not be in the ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate GhWideCylinder / ghWideCylinder_m (w S σ L s q) in M using Z, K, Z.1, J :=
  ⟪∀ x ∈ σ, GhWideAt(w,S,L,q,x) ↔ s ⊆ x⟫
set_predicate GhWideCylinderTable / ghWideCylinderTable_m (w S σ B L C) in M using Z, K, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(C) ∧ ∀ s q, rd_entry0_sat_l(s,q,C) ↔
    s ∈ S ∧ q ∈ B ∧ GhWideCylinder(w,S,σ,L,s,q)⟫

private theorem basic_up {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {s c : N.Domain} (h : Bbasic_d (kp_pair_l (ZF.modelsKP W)) s c) :
    Bbasic_d J (e.map s) (e.map c) := by
  obtain ⟨z,T,P,F,empty,t,p,f,pack⟩ := h
  have sing {a A : N.Domain} (v : N.IsSingletonOf A a) : M.IsSingletonOf (e.map A) (e.map a) := by
    intro y
    constructor
    · intro ya
      obtain ⟨u,ua,rfl⟩ := (e.full A y).mp ya
      exact congrArg e.map ((v u).mp ua)
    · rintro rfl
      exact e.mem.mpr ((v a).mpr rfl)
  exact ⟨e.map z,e.map T,e.map P,e.map F,fun y yz => ((e.full z y).mp yz).elim fun u h => empty u h.1,
    sing t,image_kpair_l e.map e.full p,sing f,gh_wide_pack_up Z W e pack⟩

theorem gh_woodin_local_cylinders {w S p σ B L : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w S) (hs : Hb_d p S)
    (os : Ob_d p σ) (hb : Hb_d p B) (hl : Hb_d p L)
    (labels : GhWideTraceLabels Z w S p σ B) (reps : GhWideTraceReps Z p B L) :
    ∃ C, Hb_d p C ∧ M.IsSetFunctionFromTo J C S B ∧ GhWideCylinderTable Z w S σ B L C := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have ord := hw.isOrdinal K
  have total s (ss : M.mem s S) : ∃ q, M.mem q B ∧ GhWideCylinder Z w S σ L s q := by
    let si : N.Domain := ⟨s,ha_trans_l hs ss⟩
    obtain ⟨c,basic⟩ := bbasic_exists_l (kp_pair_l (ZF.modelsKP W)) (ZF.modelsKP W) si
    have bc := bbasic_correct_l J Z hw space ss (basic_up Z W e basic)
    have v : GhWideCode Z w S (e.map c) := ⟨w,S,ord,space,bc.1⟩
    obtain ⟨q,qb,read⟩ := gh_wide_class_of_valid_code Z labels reps c.property v
    exact ⟨q,qb,fun x xs => (read x xs).trans ((gh_wide_code_read_iff Z bc.1 v).trans (bc.2 x))⟩
  obtainₛ (point) C,fn,rd := ⟪s ∈ S ↦ q ∈ B | q ∈ B ∧ GhWideCylinder(w,S,σ,L,s,q)⟫ using J
  case unique =>
    intro s _ a b h g
    exact gh_wide_label_ext Z labels reps h.1 g.1 (fun x xs => (h.2 x xs).trans (g.2 x xs).symm)
  have tab : GhWideCylinderTable Z w S σ B L C := ⟨fn.1.1,rd⟩
  let φ : UnarySchema 5 := ⟨closedₛ ghWideCylinderTable_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [w,S,σ,B,L].get i,fun _ => p⟩
  have od : Ob_d p C := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p ord) (Fin.cases (oa_bracket_l.mp (ha_oa_l hs))
      (Fin.cases os (Fin.cases (oa_bracket_l.mp (ha_oa_l hb)) (Fin.cases (oa_bracket_l.mp (ha_oa_l hl))
      (fun i => i.elim0))))))
    intro V
    have law : φ.denote ρ V ↔ GhWideCylinderTable Z w S σ B L V := by
      simp only [φ,schema_eval,ghWideCylinderTable_sat_l Z]
      rfl
    exact law.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 tab.1
      (fun s q => (h.2 s q).trans (tab.2 s q).symm),fun eq => eq.symm ▸ tab⟩
  refine ⟨C,ha_of_members_l Z (oa_bracket_l.mpr od) (fun t tc => ?_),fn,tab⟩
  obtain ⟨s,q,kp⟩ := fn.1.1 t tc
  obtain ⟨ss,qb,_⟩ := (tab.2 s q).mp ⟨t,kp,tc⟩
  exact ha_kpair_l Z (ha_trans_l hs ss) (ha_trans_l hb qb) kp

#print axioms gh_woodin_local_cylinders
end UltimateL.Intro.RankMarker
