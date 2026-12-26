import UltimateL_WoodinGHReadyRootsCofinal

/-! In the very same generated universe, true ready Jensen layers
passing the original decoder occur cofinally below Θ, for each fixed
OD real x. This is a cofinality statement about possible witnesses,
not an assertion that the least witness is large, nor a homogeneous
presentation of any of the constructed levels. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
theorem gh_hull_fix_tuple {w R S F U L G u : M.Domain}
    (real : Baire_d J w R) (trS : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo J F R S) (fO : M.IsSetSurjectiveOnto J F R S)
    (trU : M.TransitiveSet U) (lU : M.MemberSubset L U)
    (trL : M.TransitiveSet L) (ul : M.mem u L)
    (gF : M.IsSetFunctionFromTo J G R L) (gO : M.IsSetSurjectiveOnto J G R L)
    (uL : ∀ y, M.mem y U → La_d S y) :
    ∃ B H, M.TransitiveSet B ∧
      M.IsSetFunctionFromTo J H R B ∧ M.IsSetSurjectiveOnto J H R B ∧
      ∃ incl : M.MemberSubset L B, ∀ {n} (v : Fin n → M.Domain)
      (vl : ∀ i, M.mem (v i) L) (ψ : Formula 1 n), ψ.FreeClosed →
        (Formula.satisfies (⟨fun i => ⟨v i,incl _ (vl i)⟩,fun _ => ⟨u,incl _ ul⟩⟩ :
            Env (rt_model_l B ⟨⟨u,incl _ ul⟩⟩) n) ψ ↔
         Formula.satisfies (⟨fun i => ⟨v i,lU _ (vl i)⟩,fun _ => ⟨u,lU _ ul⟩⟩ :
            Env (rt_model_l U ⟨⟨u,lU _ ul⟩⟩) n) ψ) := by
  obtain ⟨c,T,model,mem⟩ := smdl_membership_l J Z (X := U) ⟨u,lU u ul⟩
  let native : Smem_d J c U T := ⟨model,mem⟩
  obtain ⟨C,codes⟩ := scode_exists_l J Z real.1
  obtain ⟨z,k,f,i,_sg,sz,_,_⟩ := source_compile_l J Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have cne : ∃ y, M.mem y C := ⟨z,(codes z).mpr ⟨k,f,i,sz⟩⟩
  obtain ⟨N,d,Q,inc,⟨h,hF,hO⟩,sub,el⟩ := real_elementary_hull_surj Z real trS fF fO
    model codes cne uL lU ul ⟨G,gF,gO⟩
  obtain ⟨B,P,tB,iso,lawP⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((selem_sigma1_sub_l J Z real.1 native sub el).extensional_l Z.1 trU)
  obtain ⟨e,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z real.1 iso (smem_sub_l J native sub)
  have jF := el'.target_sub_l J Z.1 sub el
  have pB := iso.bijection_l K
  have fixed x (xl : M.mem x L) : M.PairMember J x x j := by
    obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (inc x xl)
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) trL inc xl ((lawP x y).mp xy).2
    subst y
    exact (inv x x).mpr xy
  obtainₛ H,HF,read := ⟪P ∘ h⟫ via hF,pB.1.1
  have incl : M.MemberSubset L B := fun x xl => jF.1.1.input_mem_of_pairMember (fixed x xl)
  refine ⟨B,H,tB,HF,?_,incl,?_⟩
  · intro y hy
    obtain ⟨v,vN,vy⟩ := pB.2 y hy
    obtain ⟨r,rR,rv⟩ := hO v vN
    exact ⟨r,rR,(read r y).mpr ⟨rR,v,rv,vy⟩⟩
  · intro n v vl ψ cl
    let ρ : Env (rt_model_l B ⟨⟨u,incl _ ul⟩⟩) n :=
      ⟨fun i => ⟨v i,incl _ (vl i)⟩,fun _ => ⟨u,incl _ ul⟩⟩
    let η : Env (rt_model_l U ⟨⟨u,lU _ ul⟩⟩) n :=
      ⟨fun i => ⟨v i,lU _ (vl i)⟩,fun _ => ⟨u,lU _ ul⟩⟩
    exact (smem_formula_l J memB _ ψ ρ).trans
      ((smap_source_l J Z real.1 memB.1 native.1 jF ψ cl ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩
        (fun i => fixed (v i) (vl i))).trans (smem_formula_l J native _ ψ η).symm)

#print axioms gh_hull_fix_tuple
end UltimateL.Intro.RankMarker
