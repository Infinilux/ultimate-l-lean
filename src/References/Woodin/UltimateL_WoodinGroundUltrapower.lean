import UltimateL_PrelimMeasure
import YesMetaZFC.Model.SetTheory.ReducedPower.FullEmbedding
import YesMetaZFC.Model.SetTheory.ReducedPower.WellFounded
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # Ground set realization of a bounded fine ultrapower

For a nonempty transitive ground set, form the internal reduced power
on its actual full function space. Uniform countable completeness
proves that this coded quotient relation is internally well-founded.
Pointwise extensional equality, not external well-foundedness, gives
extensionality and hence the ground-internal transitive collapse. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem bounded_reduced_power_extensional
    {ω S X U R G c p A Q d : M.Domain}
    (hw : M.IsOmega ω) (U₀ : FilterZF.Maximal_d (ℳ := M) S U)
    (tr : M.TransitiveSet X) (source : Smdl_d I d X R)
    (read : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (space : M.IsFunctionSpace I G S X)
    (model : Rp_model_d I S X U R c G p A Q) :
    Wc_ext_d A Q := by
  let L := smdl_structure_l I (R := R) source.2.1
  let N := smdl_structure_l I (R := Q) model.code.2.1
  let ex : Extensional L := smem_ext_l I source read tr Z.1
  intro x hx y hy same
  obtain ⟨f,fx⟩ := (model.map.range x).mp hx
  obtain ⟨g,gy⟩ := (model.map.range y).mp hy
  let r : N.Domain := ⟨x,hx⟩
  let t : N.Domain := ⟨y,hy⟩
  let ρ : Env N 2 := ⟨Fin.cases r (fun _ => t),fun _ => r⟩
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := by simp [φ]
  have ext : Formula.satisfies ρ φ :=
    (Formula.satisfies_extensionalEq_iff ρ (.bound 0) (.bound 1)).mpr (fun z => same z.val z.property)
  obtain ⟨B,bU,point⟩ := (rp_full_source_l C hw U₀ source model space φ closed
    (Fin.cases f (fun _ => g)) ρ (Fin.cases fx (fun _ => gy))).mp ext
  apply (rp_kernel_l I Z.1 U₀.1.base_l model.map fx gy).mpr
  refine ⟨B,bU,?_⟩
  intro z hz
  obtain ⟨η,entry,he⟩ := point z hz
  have eq := (Formula.satisfies_extensionalEq_iff_eq ex η (.bound 0) (.bound 1)).mp he
  refine ⟨(η.bound 0).val,(η.bound 0).property,entry 0,?_⟩
  change η.bound 0 = η.bound 1 at eq
  rw [eq]
  exact entry 1

/-- The transitive collapse is an actual set of the ground model,
formed from all internal functions from the measure carrier to X.
This is not the collapse of j''X in the ultrapower. -/
theorem fine_bounded_ground_collapse
    {ω δ L S U X : M.Domain} (h : FineNormal I δ L S U)
    (hw : M.IsOmega ω) (small : M.CardinalLess I ω δ)
    (tr : M.TransitiveSet X) (nonempty : ∃ x, M.mem x X) :
    ∃ R G c p A Q B F,
      (∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y) ∧
      M.IsFunctionSpace I G S X ∧ Rp_model_d I S X U R c G p A Q ∧ Wc_iso_d A Q B F := by
  obtain ⟨d,R,source,read⟩ := smdl_membership_l I Z nonempty
  obtainₛ G,space := ⟪S ⟶ X⟫ using I
  obtain ⟨x,hx⟩ := nonempty
  obtainₛ f,fn,_ := ⟪S ↦ x⟫ using I via hx
  obtain ⟨c,p,A,Q,model⟩ := rp_model_exists_l I Z h.ultra.1.base_l
    (fun g hg => fn0_of_function_l (ZF.modelsKP Z) ((space g).mp hg))
    ⟨f,(space f).mpr fn⟩ R
  have wfX : Wf_rel_d X R := by
    intro Y sub ne
    obtain ⟨x,hx,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
    exact ⟨x,hx,fun y hy ed => least y hy ((read y x).mp ed).2.2⟩
  have common F (fn : Fn0_d ω U F) :
      ∃ v, M.mem v S ∧ ∀ i B, Rd_entry_d i B F → M.mem v B := by
    obtain ⟨D,hD,below⟩ := h.complete ω small F (fn0_function_l (ZF.modelsKP Z) fn)
    obtain ⟨v,hv⟩ := h.ultra.2.1 D hD
    exact ⟨v,h.ultra.1.1 D hD v hv,
      fun i B ib => below i (fn.bound_l ib).1 B ib v hv⟩
  have wf := rp_wf_of_countable_inter_l C hw wfX model common
  have ex := bounded_reduced_power_extensional C hw h.ultra tr source read space model
  obtain ⟨B,F,iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf ex
  exact ⟨R,G,c,p,A,Q,B,F,read,space,model,iso⟩

#print axioms fine_bounded_ground_collapse

end UltimateL.Intro.WeakCollapse
