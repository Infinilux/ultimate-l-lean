import UltimateL_WoodinGHCapturedCone

/-! For an arbitrary nonempty labelling of reals, it suffices that the
tree of finite prefixes belongs to some relative HOD. The graph and
the converging sequence are constructed or given in the outer model.
The limit is captured even if none of the individual terms are. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
local_alias "J" => pairs C

def GhLabelLimit (ω R P G h q x : V.Domain) : Prop :=
  V.IsSetFunctionFromTo J h ω R ∧ V.IsSetFunctionFromTo J q ω P ∧
    V.IsLeftFunctionProjection J x q ω ω ∧
    (∀ n b, Rd_entry_d n b h → ∃ t, Rd_entry_d b t G) ∧
    (∀ i y, Rd_entry_d i y q → ∃ m, V.mem m ω ∧
      ∀ n b t, V.mem m n → Rd_entry_d n b h → Rd_entry_d b t G → Rd_entry_d i y t)

set_option maxHeartbeats 1800000 in
theorem gh_labelled_captured_limit_dense {ω R Γ δ P G F T b t n s : V.Domain}
    (real : Baire_d J ω R) (ord : V.IsOrdinal δ)
    (prod : V.IsCartesianProduct J P ω δ) (fs : Fseq_space_d J ω P F)
    (read : GhNormTree (M := V) F G T) (code : GhCapturedTree C R Γ T)
    (bt : Rd_entry_d b t G) (nw : V.mem n ω)
    (sf : V.IsSetFunctionFromTo J s n P) (st : V.MemberSubset s t)
    (unique : ∀ b q t, Rd_entry_d b q G → Rd_entry_d b t G → q = t)
    (words : ∀ b q, Rd_entry_d b q G → V.IsSetFunctionFromTo J q ω P ∧
      V.IsLeftFunctionProjection J b q ω ω) :
    ∃ h q x, RealCapture D R Γ x ∧ V.MemberSubset s q ∧ GhLabelLimit C ω R P G h q x := by
  obtain ⟨T',tree,read'⟩ := gh_norm_tree D F G
  obtain rfl : T' = T := D.1.eq_of_same_members _ _ (fun a => (read' a).trans (read a).symm)
  obtain ⟨tf,bp⟩ := words b t bt
  have branch : Branch_d (M := V) F T' t :=
    fun a af at' => (read a).mpr ⟨af,b,t,bt,at'⟩
  obtain ⟨x,q,cap,fn,path,left,sq⟩ :=
    gh_captured_projection_dense C real.1 ord prod fs tree code tf branch bp nw sf st
  let refl : FullMap V V := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have choice := gh_choice_of_full_reals D C refl real real
  obtainₛ U,hu := ⟪ω ∪ R⟫
  obtainₛ B,hB,near := ⟪n,b ∈ U | GhNormNear(P,G,q,n,b)⟫ using J
  have tot (n) (nw : V.mem n ω) : ∃ b, V.mem b R ∧ Rd_entry_d n b B := by
    obtain ⟨s,fn',res,_⟩ := ds_prefix_l J D real.1 fn nw
    obtain ⟨_,b,t,entry,st⟩ := (read s).mp
      (path s ((fs s).mpr ⟨n,nw,fn'⟩) ((ds_restrict_iff_l J fn' fn.1).mp res))
    have br := (real.2 b).mpr (words _ _ entry).2.1
    refine ⟨b,br,(near n b).mpr ⟨(hu n).mpr (.inl nw),(hu b).mpr (.inr br),t,entry,?_⟩⟩
    intro i h y _ iy
    obtain ⟨p,kp,ps⟩ := (res.2 i y).mpr ⟨h,iy⟩
    exact ⟨p,kp,st p ps⟩
  obtain ⟨h,hf,works⟩ := choice ω B (fun _ => id) tot
  refine ⟨h,q,x,cap,sq,hf,fn,left,?_,?_⟩
  · intro n b nb
    obtain ⟨_,_,t,bt,_⟩ := (near n b).mp (works n b nb)
    exact ⟨t,bt⟩
  · intro i y iy
    refine ⟨i,fn.input_mem_of_pairMember iy,?_⟩
    intro n b t iN nb bt
    obtain ⟨_,_,t',bt',ok⟩ := (near n b).mp (works n b nb)
    exact unique b t' t bt' bt ▸ ok i iN y (fn.output_mem_of_pairMember iy) iy

#print axioms gh_labelled_captured_limit_dense
end UltimateL.Intro.RankMarker
