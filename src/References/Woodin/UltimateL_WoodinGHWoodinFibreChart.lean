import UltimateL_WoodinGHWoodinLocalAlgebra
import UltimateL_WoodinGHWoodinWideCylinder

/-! The entire local proof has first-order, unique output data. This lets
the surrounding non-choice model collect the varying ground-model fibres
before forming the ultrapower. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

set_predicate GhWideFibre / ghWideFibre_m (w S p σ B O z L C) in M using Z, K, Z.1, J :=
  ⟪GhWideTraceLabels(w,S,p,σ,B) ∧ GhWideTraceReps(p,B,L) ∧ GhWideOrderLaw(w,S,σ,B,L,O) ∧
    z ∈ B ∧ (∀ x ∈ σ, ¬ GhWideAt(w,S,L,z,x)) ∧ GhWideCylinderTable(w,S,σ,B,L,C)⟫

theorem gh_wide_fibre_unique {w S p σ B O z L C B' O' z' L' C' : M.Domain}
    (h : GhWideFibre Z w S p σ B O z L C) (g : GhWideFibre Z w S p σ B' O' z' L' C') :
    B = B' ∧ O = O' ∧ z = z' ∧ L = L' ∧ C = C' := by
  obtain ⟨lab,rep,ord,zb,zr,cy⟩ := h
  obtain ⟨lab',rep',ord',zb',zr',cy'⟩ := g
  obtain rfl := Z.1.eq_of_same_members B B' (fun q => (lab q).trans (lab' q).symm)
  obtain rfl := rep.1.eq_of_pairMember_iff Z.1 rep'.1 (fun i d => (rep.2 i d).trans (rep'.2 i d).symm)
  obtain rfl := ord.1.eq_of_pairMember_iff Z.1 ord'.1 (fun a b => (ord.2 a b).trans (ord'.2 a b).symm)
  exact ⟨rfl,rfl,gh_wide_label_ext Z lab rep zb zb' (fun x xs => iff_of_false (zr x xs) (zr' x xs)),rfl,
    cy.1.eq_of_pairMember_iff Z.1 cy'.1 (fun s q => (cy.2 s q).trans (cy'.2 s q).symm)⟩

theorem gh_wide_fibre_exists {w S p σ : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d J w w S)
    (hs : Hb_d p S) (os : Ob_d p σ) :
    let N := hb_model_l Z p
    let I := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))
    ∃ B O z L C : N.Domain,
      GhWideFibre Z w S p σ B.val O.val z.val L.val C.val ∧ Cba_d I B O z ∧
      M.IsSetFunctionFromTo J C.val S B.val ∧
      ∀ x, M.mem x σ → Generic_d N B O z (fun q => N.mem q B ∧ GhWideAt Z w S L.val q.val x) := by
  obtain ⟨b,o,z,l,labels,reps,order,ba,point⟩ := gh_woodin_local_hod_code_algebra Z hw hs os
  obtain ⟨c,hc,fn,tab⟩ := gh_woodin_local_cylinders Z hw space hs os b.property l.property labels reps
  have zero x (xs : M.mem x σ) (xv : GhWideAt Z w S l.val z.val x) : False :=
    ((point x xs).proper z ⟨ba.bot_mem,xv⟩).2 rfl
  exact ⟨b,o,z,l,⟨c,hc⟩,⟨labels,reps,order,ba.bot_mem,zero,tab⟩,ba,fn,point⟩

/-- A row recovered from its first-order graph has exactly the verified
inner forcing interpretation, not merely a metatheoretic truth relation. -/
theorem gh_wide_fibre_sound {w S p σ : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d J w w S)
    (hs : Hb_d p S) (os : Ob_d p σ) {B O z L C : (hb_model_l Z p).Domain}
    (h : GhWideFibre Z w S p σ B.val O.val z.val L.val C.val) :
    let N := hb_model_l Z p
    let I := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))
    Cba_d I B O z ∧ M.IsSetFunctionFromTo J C.val S B.val ∧
      ∀ x, M.mem x σ → Generic_d N B O z (fun q => N.mem q B ∧ GhWideAt Z w S L.val q.val x) := by
  obtain ⟨b,o,t,l,c,g,ba,fn,all⟩ := gh_wide_fibre_exists Z hw space hs os
  obtain ⟨b',o',t',l',c'⟩ := gh_wide_fibre_unique Z g h
  obtain rfl := Subtype.ext b'; obtain rfl := Subtype.ext o'; obtain rfl := Subtype.ext t'
  obtain rfl := Subtype.ext l'; obtain rfl := Subtype.ext c'
  exact ⟨ba,fn,all⟩

#print axioms gh_wide_fibre_exists
#print axioms gh_wide_fibre_sound
end UltimateL.Intro.RankMarker
