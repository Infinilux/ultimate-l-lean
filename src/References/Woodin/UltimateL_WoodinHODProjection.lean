import UltimateL_WoodinADCapture
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank

/-! For a tree in HOD, an existential branch through a fixed old real's
section can be recovered in HOD. This uses internal DC only in the
inner model and needs no external well-foundedness. The existence of the
homogeneous trees for the desired pointclass is a separate matter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

universe u v
section Maps
variable {N : Structure.{u}} {M : Structure.{v}} (W : N.Models ZF) (Z : M.Models ZF)
    (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W Z

private theorem rankImage {w Q T a f : N.Domain} :
    Cg_rank_d (M := N) w Q T a f ↔
      Cg_rank_d (M := M) (e.map w) (e.map Q) (e.map T) (e.map a) (e.map f) := by
  let ρ : Env N 5 := ⟨fun i => [w,Q,T,a,f].get i, fun _ => w⟩
  exact (cg_rank0_sat_l (ZF.modelsKP W) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (cg_rank0_sat_l (ZF.modelsKP Z) (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

private theorem branchImage {w Q T x f : N.Domain} :
    Mh_branch_d (M := N) w Q T x f ↔
      Mh_branch_d (M := M) (e.map w) (e.map Q) (e.map T) (e.map x) (e.map f) := by
  let ρ : Env N 5 := ⟨fun i => [w,Q,T,x,f].get i, fun _ => w⟩
  exact (mh_branch_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (mh_branch_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (mh_branch_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

private theorem treeImage {w Q T : N.Domain} :
    Mh_tree_d (M := N) w Q T ↔
      Mh_tree_d (M := M) (e.map w) (e.map Q) (e.map T) := by
  let ρ : Env N 3 := ⟨fun i => [w,Q,T].get i, fun _ => w⟩
  exact (mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
      (mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))

private theorem sectionImage {w Q T x C : N.Domain} :
    Mh_section_d (M := N) w Q T x C ↔
      Mh_section_d (M := M) (e.map w) (e.map Q) (e.map T) (e.map x) (e.map C) := by
  let ρ : Env N 5 := ⟨fun i => [w,Q,T,x,C].get i, fun _ => w⟩
  exact (mh_section_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (mh_section_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (mh_section_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

/-- The inner and outer projections agree on inner reals for **the same
tree**. The inner finite-sequence space is not assumed equal to the
outer finite-sequence space. An arbitrary incoming branch is replaced
by some inner branch; it is not claimed to be pulled back. -/
theorem projection_trace_of_inner_tree {w Q T F x : N.Domain} {G : M.Domain}
    (hw : N.IsOmega w) (dc : Dc_d I w)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d J (e.map w) (e.map Q) G)
    (tr : Tree_d (M := N) F T) :
    Tp_projection_d I w w Q F T x ↔
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) G (e.map T) (e.map x) := by
  have hw' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have tr' := (mh_tree_iff_l Z hw' gs).mp ((treeImage W Z e).mp ((mh_tree_iff_l W hw fs).mpr tr))
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨e.map q,(mh_branch_iff_l Z hw' gs).mp ?_⟩
    exact (branchImage W Z e).mp ((mh_branch_iff_l W hw fs).mpr hq)
  · rintro ⟨q,hq⟩
    have hbranch := (mh_branch_iff_l Z hw' gs).mpr hq
    let ρ : Env N 2 := ⟨fun i => [w,x].get i, fun _ => w⟩
    have same : Fn0_d (M := N) w w x ↔ Fn0_d (M := M) (e.map w) (e.map w) (e.map x) :=
      (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
        ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
        (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 0) (.bound 1)))
    have fx := same.mpr hbranch.2.1
    obtain ⟨C,sec⟩ := mh_section_exists_l W.1 (ZF.separates_l W) w Q T x
    have tc := Mh_section_d.tree_l W fs tr sec
    have sec' := (sectionImage W Z e).mp sec
    have tc' := Mh_section_d.tree_l Z gs tr' sec'
    have bc := (Mh_section_d.branch_l Z hw' gs sec' hq.1 hbranch.2.1).mpr hbranch
    by_cases path : ∃ p, N.IsSetFunctionFromTo I p w Q ∧ Branch_d (M := N) F C p
    · obtain ⟨p,pf,pb⟩ := path
      exact ⟨p,(mh_branch_iff_l W hw fs).mp ((Mh_section_d.branch_l W hw fs sec pf fx).mp pb)⟩
    · obtain ⟨a,f,rank⟩ := tree_rank_l W hw dc fs tc (fun p pf pb => path ⟨p,pf,pb⟩)
      have r' := (rankImage W Z e).mp rank
      exact (Cg_rank_d.no_branch_l Z hw' gs tc' r' hq.1 bc).elim

#print axioms projection_trace_of_inner_tree

end Maps

/-- The literal trace on HOD of the outer projection belongs to HOD,
provided the tree and its alphabet already belong to HOD. No determinacy
or choice is assumed outside HOD. This is not a construction of an OD
homogeneity system or of an elementary HC trace. -/
theorem hod_projection_trace {M : Structure.{v}} (Z : M.Models ZF)
    {w Q T : (hod_model_l Z).Domain} {G : M.Domain}
    (hw : (hod_model_l Z).IsOmega w)
    (tr : Mh_tree_d (M := hod_model_l Z) w Q T)
    (gs : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w.val Q.val G) :
    ∃ B : M.Domain, Hod_d (M := M) B ∧ ∀ x, M.mem x B ↔
      Hod_d (M := M) x ∧ Tp_projection_d (kp_pair_l (ZF.modelsKP Z))
        w.val w.val Q.val G T.val x := by
  let H := hod_model_l Z
  let C := hod_zfc Z
  let W := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I W hw Q
  obtain ⟨R,real⟩ := baire_exists_l I W hw
  obtain ⟨B,read⟩ := tp_payoff_l W w w Q F T R
  have agree (x : H.Domain) :=
    projection_trace_of_inner_tree W Z e (x := x) hw (ZFC.dc_l I C hw) fs gs
      ((mh_tree_iff_l W hw fs).mp tr)
  refine ⟨B.val,B.property,fun x => ?_⟩
  constructor
  · intro h
    let b : H.Domain := ⟨x,hod_transitive_l B.property h⟩
    exact ⟨b.property,(agree b).mp ((read b).mp h).2⟩
  · rintro ⟨hx,p⟩
    let b : H.Domain := ⟨x,hx⟩
    have small := (agree b).mpr p
    obtain ⟨q,good⟩ := small
    exact (read b).mpr ⟨(real.2 b).mpr good.2.2.1, q,good⟩

#print axioms hod_projection_trace


/-- A nonempty projection of an **ordinal-definable** tree on
ω × λ contains a HOD real. T is not assumed hereditarily OD.  This is
the witness-recovery step for a query for which an OD tree presentation
has actually been provided; ordinary UB of the payoff does not provide
such a presentation by this result. -/
theorem hod_witness_of_od_tree {M : Structure.{v}} (Z : M.Models ZF)
    {w κ Q G T : M.Domain} (hw : M.IsOmega w) (ok : M.IsOrdinal κ)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q w κ)
    (gs : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Q G)
    (tree : Tree_d (M := M) G T) (od : Od_d (M := M) T)
    (has : ∃ x, Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q G T x) :
    ∃ x, Hod_d (M := M) x ∧ Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q G T x := by
  let H := hod_model_l Z
  let C := hod_zfc Z
  let W := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have uo := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hu
  obtain rfl : e.map u = w := uo.eq_l Z.1 hw
  let l : H.Domain := ⟨κ,hod_ordinal_l Z ok⟩
  obtain ⟨q,qp⟩ := ZF.exists_cartesianProduct W I u l
  have qp' : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) (e.map q) (e.map u) κ :=
    image_product_l e.map e.inj e.full qp
  obtain rfl : e.map q = Q := Z.1.eq_of_same_members _ _
    (fun t => (qp' t).trans (prod t).symm)
  obtain ⟨f,fs⟩ := ZF.fseq_space_exists_l I W hu q
  have fs' := image_fseq_l W Z e.map e.inj e.full hu uo fs
  obtain rfl : e.map f = G := Z.1.eq_of_same_members _ _
    (fun t => (fs' t).trans (gs t).symm)
  have ht : Hod_d (M := M) T := hod_of_od_members Z od
    (fun p hp => hod_transitive_l f.property (tree.1 p hp))
  let t : H.Domain := ⟨T,ht⟩
  have ti : Tree_d (M := H) f t := (mh_tree_iff_l W hu fs).mp
    ((treeImage W Z e (T := t)).mpr ((mh_tree_iff_l Z hw gs).mpr tree))
  have ex : ∃ p, H.IsSetFunctionFromTo I p u q ∧ Branch_d (M := H) f t p := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,R,rk⟩ := tree_rank_l W hu (ZFC.dc_l I C hu) fs ti
      (fun p fp br => no ⟨p,fp,br⟩)
    obtain ⟨_,p,fp,br,_⟩ := has
    exact Cg_rank_d.no_branch_l Z hw gs tree ((rankImage W Z e).mp rk) fp br
  obtain ⟨p,fp,br⟩ := ex
  obtain ⟨d,left⟩ := tp_left_l I W qp
  obtain ⟨x,_,recode⟩ := ZF.fseq_compose_l I W left.1 fp
  have inner : Tp_projection_d I u u q f t x := ⟨p,fp,br,(left.projection_l I W fp).mp recode⟩
  exact ⟨x.val,x.property,(projection_trace_of_inner_tree W Z e hu (ZFC.dc_l I C hu)
    fs gs ti).mp inner⟩

#print axioms hod_witness_of_od_tree

end UltimateL.Intro.RankMarker
