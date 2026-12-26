import UltimateL_WoodinGHNamedFormula
import YesMetaZFC.SetTheory.InnerModel.OD.Relations

/-! A tree from an ordinal-definable semiscale. The graph pairs the
digits of each real with its successive ordinal norms. Convergence
is formulated for actual sequences of reals inside the model, using
eventual agreement at each coordinate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- q is the paired real and norm sequence of b. The weak limit
condition concerns membership only, without a comparison of norms
at the limit. -/
structure GhSemiscale (ω R P G : M.Domain) (test : M.Domain → Prop) : Prop where
  domain : ∀ b, test b ↔ ∃ q, Rd_entry_d b q G
  unique : ∀ b q t, Rd_entry_d b q G → Rd_entry_d b t G → q = t
  words : ∀ b q, Rd_entry_d b q G → M.IsSetFunctionFromTo J q ω P ∧
    M.IsLeftFunctionProjection J b q ω ω
  limit : ∀ h q x, M.IsSetFunctionFromTo J h ω R →
    M.IsSetFunctionFromTo J q ω P → M.IsLeftFunctionProjection J x q ω ω →
    (∀ n b, Rd_entry_d n b h → test b) →
    (∀ i y, Rd_entry_d i y q → ∃ m, M.mem m ω ∧
      ∀ n b t, M.mem m n → Rd_entry_d n b h → Rd_entry_d b t G → Rd_entry_d i y t) → test x

set_predicate GhNormTree / ghNormTree_m (F G T) in M :=
  ⟪∀ s, s ∈ T ↔ s ∈ F ∧ ∃ b q, rd_entry0_sat_l(b,q,G) ∧ s ⊆ q⟫

set_predicate GhNormNear / ghNormNear_m (P G q n b) in M :=
  ⟪∃ t, rd_entry0_sat_l(b,t,G) ∧ ∀ i ∈ n, ∀ y ∈ P,
    rd_entry0_sat_l(i,y,q) → rd_entry0_sat_l(i,y,t)⟫

include Z in
theorem gh_norm_tree (F G : M.Domain) :
    ∃ T, Tree_d (M := M) F T ∧ GhNormTree (M := M) F G T := by
  obtainₛ T,read := ⟪s ∈ F | ∃ b q, rd_entry0_sat_l(b,q,G) ∧ s ⊆ q⟫
  refine ⟨T,⟨fun s h => ((read s).mp h).1,?_⟩,read⟩
  intro s st r rf sub
  obtain ⟨_,b,q,hit,sq⟩ := (read s).mp st
  exact (read r).mpr ⟨rf,b,q,hit,fun p hp => sq p (sub p hp)⟩

theorem gh_norm_tree_projection {ω R P G F T : M.Domain} {test : M.Domain → Prop}
    (real : Baire_d J ω R) (choice : Rcc_d J ω R) (fs : Fseq_space_d J ω P F)
    (scale : GhSemiscale Z ω R P G test) (read : GhNormTree (M := M) F G T) (x : M.Domain) :
    Tp_projection_d J ω ω P F T x ↔ test x := by
  constructor
  · rintro ⟨q,fn,path,left⟩
    obtainₛ U,hu := ⟪ω ∪ R⟫
    obtainₛ B,hB,near := ⟪n,b ∈ U | GhNormNear(P,G,q,n,b)⟫ using J
    have tot (n) (nw : M.mem n ω) : ∃ b, M.mem b R ∧ Rd_entry_d n b B := by
      obtain ⟨s,fn',res,_⟩ := ds_prefix_l J Z real.1 fn nw
      obtain ⟨_,b,t,entry,st⟩ := (read s).mp
        (path s ((fs s).mpr ⟨n,nw,fn'⟩) ((ds_restrict_iff_l J fn' fn.1).mp res))
      have br := (real.2 b).mpr (scale.words _ _ entry).2.1
      refine ⟨b,br,(near n b).mpr ⟨(hu n).mpr (.inl nw),(hu b).mpr (.inr br),t,entry,?_⟩⟩
      intro i h y _ iy
      obtain ⟨p,kp,ps⟩ := (res.2 i y).mpr ⟨h,iy⟩
      exact ⟨p,kp,st p ps⟩
    obtain ⟨h,hf,works⟩ := choice ω B (fun _ => id) tot
    apply scale.limit h q x hf fn left
    · intro n b nb
      obtain ⟨_,_,t,bt,_⟩ := (near n b).mp (works n b nb)
      exact (scale.domain b).mpr ⟨t,bt⟩
    · intro i y iy
      refine ⟨i,fn.input_mem_of_pairMember iy,?_⟩
      intro n b t iN nb bt
      obtain ⟨_,_,t',bt',ok⟩ := (near n b).mp (works n b nb)
      exact scale.unique b t' t bt' bt ▸ ok i iN y (fn.output_mem_of_pairMember iy) iy
  · intro hit
    obtain ⟨q,xq⟩ := (scale.domain x).mp hit
    obtain ⟨fn,left⟩ := scale.words x q xq
    exact ⟨q,fn,fun s sf sq => (read s).mpr ⟨sf,x,q,xq,sq⟩,left⟩

include Z in
theorem gh_norm_tree_od {ω δ P F G T : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (prod : M.IsCartesianProduct J P ω δ) (fs : Fseq_space_d J ω P F) (og : Od_d G)
    (read : GhNormTree (M := M) F G T) : Od_d T := by
  have ow : Ob_d (M := M) ω ω := ob_parameter_l Z ω
  have op := ob_product_l Z ω ow (ob_ordinal_l Z ω ord) prod
  let seg : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let η : Env M 2 := ⟨fun i => [ω,P].get i,fun _ => ω⟩
  have of' : Ob_d (M := M) ω F := by
    refine ob_closed_l Z ω seg η (Fin.cases ow (Fin.cases op (fun i => i.elim0))) ?_
    intro A
    have law : seg.denote η A ↔ Fseq_space_d J ω P A := by
      simp only [seg,schema_eval,fseq_space_sat_l J Z.1]
      rfl
    exact law.trans ⟨fun a => Z.1.eq_of_same_members A F (fun s => (a s).trans (fs s).symm),
      fun eq => eq.symm ▸ fs⟩
  let ψ : UnarySchema 2 := ⟨closedₛ ghNormTree_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [F,G].get i,fun _ => ω⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z))).mp
  refine ob_closed_l Z ω ψ ρ (Fin.cases of' (Fin.cases (ob_of_od_l Z ω og) (fun i => i.elim0))) ?_
  intro S
  have law : ψ.denote ρ S ↔ GhNormTree (M := M) F G S := by
    simp only [ψ,schema_eval,ghNormTree_sat_l Z.1]
    rfl
  exact law.trans ⟨fun a => Z.1.eq_of_same_members S T (fun s => (a s).trans (read s).symm),
    fun eq => eq.symm ▸ read⟩

#print axioms gh_norm_tree_projection
#print axioms gh_norm_tree_od
end UltimateL.Intro.RankMarker
