import UltimateL_WoodinHODLocalTreeCertificate
import UltimateL_WoodinLocalUBBuild

/-! The HC code is read with the opposite sign to the highly complete
tree.  The trace of the code is constructed here.  Only ambient OD of
the tree and its measure table is used, with the tree alphabet an
ordinal.  Producing these systems from determinacy is a separate step. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "CZ" => hod_zfc Z
local_alias "W" => ZFC.models_zf_l CZ
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 180000 in
include Z in
/-- Descend the ambient negative tree and its alphabet, and identify
the exact HOD predicate on which the measures work. No HOD code,
HOD tree, or HOD measures are supplied. -/
theorem hod_negative_hc_presentation {w R k : H.Domain} (real : Baire_d I w R)
    (code : M.Domain → Prop) {p indices Q S T C F : M.Domain}
    (op : M.IsOrdinal p) (words : Fseq_space_d J w.val w.val indices)
    (pair : M.IsCartesianProduct J Q w.val p) (space : Fseq_space_d J w.val Q S)
    (tree : Tree_d S T) (odT : Od_d T) (odF : Od_d F) (fn : Fn0_d indices C F)
    (rows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U)
    (hom : StrongPrefixHomogeneity Z w.val p Q S T F)
    (sign : ∀ x, Fn0_d w.val w.val x →
      (Tp_projection_d J w.val w.val Q S T x ↔ ¬ code x)) :
    ∃ B : H.Domain, (∀ x, H.mem x B ↔ H.mem x R ∧ ¬ code x.val) ∧
      Nonempty (HODStrongPresentation Z w B k) := by
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have ow := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) real.1
  let l : H.Domain := ⟨p,hod_ordinal_l Z op⟩
  obtain ⟨a,aw⟩ := ZF.fseq_space_exists_l I W real.1 w
  have aw' := image_fseq_l W Z e.map e.inj e.full real.1 ow aw
  obtain rfl : e.map a = indices := Z.1.eq_of_same_members _ _
    (fun t => (aw' t).trans (words t).symm)
  obtain ⟨q,qp⟩ := ZF.exists_cartesianProduct W I w l
  have qp' : M.IsCartesianProduct J (e.map q) w.val p := image_product_l e.map e.inj e.full qp
  obtain rfl : e.map q = Q := Z.1.eq_of_same_members _ _
    (fun t => (qp' t).trans (pair t).symm)
  obtain ⟨f,fs⟩ := ZF.fseq_space_exists_l I W real.1 q
  have fs' := image_fseq_l W Z e.map e.inj e.full real.1 ow fs
  obtain rfl : e.map f = S := Z.1.eq_of_same_members _ _
    (fun t => (fs' t).trans (space t).symm)
  have ht : Hod_d (M := M) T := hod_of_od_members Z odT
    (fun u hu => hod_transitive_l f.property (tree.1 u hu))
  let t : H.Domain := ⟨T,ht⟩
  have ti : Tree_d (M := H) f t :=
    ⟨fun u hu => tree.1 u.val hu,fun u hu v hv sub =>
      tree.2 u.val hu v.val hv ((image_subset_iff_l e.map e.inj e.full).mpr sub)⟩
  obtain ⟨B,read⟩ := tp_payoff_l W w w q f t R
  refine ⟨B,fun x => ?_,⟨⟨l,a,q,f,t,C,F,aw,qp,fs,ti,odF,fn,rows,hom,?_⟩⟩⟩
  · rw [read]
    apply and_congr_right
    intro hx
    have fx := fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp hx)
    have ox := (rq_fn_image_l W Z e.map e.inj e.full w w x).mp fx
    exact (projection_trace_of_inner_tree W Z e real.1 (ZFC.dc_l I CZ real.1) fs fs' ti).trans
      (sign x.val ox)
  · intro x fx
    rw [read]
    exact (and_iff_right ((real.2 x).mpr (fn0_function_l (ZF.modelsKP W) fx))).symm

#print axioms hod_negative_hc_presentation

set_option maxHeartbeats 200000 in
include Z in
/-- The ambient negative systems may use unrelated alphabets, trees
and measures at different bounds. Their HOD payoffs nevertheless
agree by extensionality, so the forcing argument applies to one actual
trace. This also constructs the positive code in HOD by separation. -/
theorem hod_hc_code_of_negative_systems (d : RankCut W)
    (C : (d.model W).Models ZFC) {w R : H.Domain} (wD : H.mem w d.X)
    (real : Baire_d I w R) (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    (code : M.Domain → Prop)
    (systems : ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
      ∃ k : H.Domain, H.IsOrdinal k ∧ H.mem w k ∧ H.mem τ k ∧ H.mem μ k ∧
        ∃ p indices Q S T D F : M.Domain, M.IsOrdinal p ∧
          Fseq_space_d J w.val w.val indices ∧ M.IsCartesianProduct J Q w.val p ∧
          Fseq_space_d J w.val Q S ∧ Tree_d S T ∧ Od_d T ∧ Od_d F ∧ Fn0_d indices D F ∧
          (∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
            ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U) ∧
          StrongPrefixHomogeneity Z w.val p Q S T F ∧
          (∀ x, Fn0_d w.val w.val x →
            (Tp_projection_d J w.val w.val Q S T x ↔ ¬ code x))) :
    ∃ A B : H.Domain, (∀ x, H.mem x A ↔ H.mem x R ∧ code x.val) ∧
      (∀ x, H.mem x B ↔ H.mem x R ∧ ¬ code x.val) ∧
      LocalTreeBaire W d w R B ∧ LocalUBAt W d w R A := by
  have descend (τ μ : H.Domain) (ot : H.IsOrdinal τ) (om : H.IsOrdinal μ)
      (td : H.mem τ d.α) (md : H.mem μ d.α) :
      ∃ k, H.IsOrdinal k ∧ H.mem w k ∧ H.mem τ k ∧ H.mem μ k ∧
        ∃ B : H.Domain, (∀ x, H.mem x B ↔ H.mem x R ∧ ¬ code x.val) ∧
          Nonempty (HODStrongPresentation Z w B k) := by
    obtain ⟨k,ok,wk,tk,mk,p,a,Q,S,T,D,F,op,aw,qp,fs,tr,odT,odF,fn,rows,hom,sign⟩ :=
      systems τ μ ot om td md
    exact ⟨k,ok,wk,tk,mk,
      hod_negative_hc_presentation Z real code op aw qp fs tr odT odF fn rows hom sign⟩
  obtain ⟨_,μ,_,om,md,_⟩ := rank_power_cardinal_bound W d C ⟨w,wD⟩
  obtain ⟨_,_,_,_,_,B,br,_⟩ := descend μ.val μ.val om om md md
  have trees : LocalTreeBaire W d w R B := by
    apply hod_local_tree_baire_of_strong_presentations Z d C wD real count
    intro τ ν ot on td nd
    obtain ⟨k,ok,wk,tk,nk,B',br',s⟩ := descend τ ν ot on td nd
    obtain rfl : B' = B := W.1.eq_of_same_members _ _ (fun x => (br' x).trans (br x).symm)
    exact ⟨k,ok,wk,tk,nk,s⟩
  have hW := ZFC.models_zf_l (hod_zfc Z)
  obtainₛ A, ar := ⟪x ∈ R | ¬ x ∈ B⟫ using I
  have law x (xr : H.mem x R) : H.mem x A ↔ ¬ H.mem x B := (ar x).trans (and_iff_right xr)
  obtain ⟨z,_,zw⟩ := real.1.1.1
  have ubB := localUBAt_of_local_complement W d CZ (ZFC.models_zf_l C) count real trees
  refine ⟨A,B,fun x => ?_,br,trees,localUBAt_compl W d ⟨z,zw⟩ law ubB⟩
  rw [ar,br]
  apply and_congr_right
  intro xr
  rw [and_iff_right xr]
  exact ⟨Classical.byContradiction,fun h no => no h⟩

#print axioms hod_hc_code_of_negative_systems

end UltimateL.Intro.RankMarker
