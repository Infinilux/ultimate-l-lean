import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import UltimateL_WoodinBoundedCondition

/-! Distinguish an exact bounded-stage trace, signed correctness on all
original full-collapse reals, and cover in other full continuations.
The last property is proved from a bounded forcing certificate. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
section Trace
variable {M : Structure.{u}} {N : Structure.{v}} (C : M.Models ZFC) (W : N.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable (i : FullMap M N)
theorem ground_trace_of_signed_images {w Ω Q F T S : M.Domain} {A : N.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    (tr : Tree_d F T) (ts : Tree_d F S)
    (signs : ∀ x, Fn0_d (i.map w) (i.map w) x →
      (Tp_projection_d J (i.map w) (i.map w) (i.map Q) (i.map F) (i.map T) x ↔ N.mem x A) ∧
      (Tp_projection_d J (i.map w) (i.map w) (i.map Q) (i.map F) (i.map S) x ↔ ¬ N.mem x A)) :
    ∃ R X, GroundPair Z w R X Ω Q F T S ∧
      ∀ x, Fn0_d w w x → (M.mem x X ↔ N.mem (i.map x) A) := by
  obtain ⟨R,real⟩ := baire_exists_l I Z hw
  obtainₛ X,read := ⟪x ∈ R | tp_projection_sat_l(w,w,Q,F,T,x)⟫ using I
  have hn := image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP W) hw
  have law {x} (fx : Fn0_d w w x) {B} (tree : Tree_d F B) :
      Tp_projection_d I w w Q F B x ↔ Tp_projection_d J (i.map w) (i.map w) (i.map Q) (i.map F)
        (i.map B) (i.map x) :=
    ⟨Tp_projection_d.image_l Z W i.map i.inj i.full pair,
     tp_projection_reflect_l Z W i.map i.inj i.full hw hn (ZFC.dc_l I C hw) pair words tree
       (fn0_function_l (ZF.modelsKP Z) fx)⟩
  have top x (fx : Fn0_d w w x) := signs (i.map x)
    (image_fn0_weak_l (ZF.modelsKP Z) W.1 i.map i.inj i.full fx)
  have trace x (fx : Fn0_d w w x) : M.mem x X ↔ N.mem (i.map x) A := (read x).trans
      ((and_iff_right ((real.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx))).trans
        ((law fx tr).trans (top x fx).1))
  refine ⟨R,X,⟨real,pair,words,tr,ts,fun x fx => ?_⟩,trace⟩
  exact ⟨(law fx tr).trans ((top x fx).1.trans (trace x fx).symm),
    (law fx ts).trans ((top x fx).2.trans (not_congr (trace x fx).symm))⟩
end Trace
section Ordinary
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
  (high : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "O" => Levy.poset Z high
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ b, Gval_d M P U P G b (e.map b))

include ground in
/-- Without assuming any measured representation or continuation
invariance, obtain an actual lower trace, both exact signed projections
in the original collapse, and two-sided coverage of all reals in
*every* full continuation that keeps a proper bounded prefix fixed. -/
theorem ordinary_bounded_persistent_pair
    (pc : Wd_proper_d I) (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {R A : E.Domain} (real : Baire_d J (e.map w) R) (sub : E.MemberSubset A R)
    (ub : UniversalBaire (M := E) (e.map w) R A) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, ∃ low : Levy Z w α K₀ P₀ U₀,
        let H := fun p => M.mem p P₀ ∧ G p
        let D := extension_l M Z P₀ U₀ P₀ H
        ∃ h : Generic_d M P₀ U₀ P₀ H, ∃ (j : FullMap M D) (i : FullMap D E),
          (∀ b, Gval_d M P₀ U₀ P₀ H b (j.map b)) ∧ (∀ b, i.map (j.map b) = e.map b) ∧
          ∃ T S R₀ X, GroundPair (preserves_zf_l (Levy.poset Z low) Z h)
            (j.map w) R₀ X (j.map Ω) (j.map Q) (j.map F) T S ∧
            (∀ x, Fn0_d (j.map w) (j.map w) x → (D.mem x X ↔ E.mem (i.map x) A)) ∧
            (∀ x, Fn0_d (e.map w) (e.map w) x →
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map T) x ↔ E.mem x A) ∧
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map S) x ↔ ¬ E.mem x A)) ∧
            ∃ β, M.mem β δ ∧ M.MemberSubset α β ∧
              ∃ Kβ Pβ Uβ, Levy Z w β Kβ Pβ Uβ ∧ PersistentCover C high j (Q := Q) (F := F) Pβ T S := by
  obtain ⟨Ω,Q,F,oΩ,q,f,α,aδ,K₀,P₀,U₀,low,h,j,i,jg,sq,T,S,t,s,signs⟩ :=
    ordinary_common_bounded_pair C high g e ground pc hw wδ reg sl real sub ub
  let ZD := preserves_zf_l (Levy.poset Z low) Z h
  let CD := preserves_zfc_l (Levy.poset Z low) C h
  have hwD := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZD) hw
  have pair := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD)) j.map j.inj j.full q
  have words := image_fseq_l Z ZD j.map j.inj j.full hw hwD f
  obtain ⟨R₀,X,gr,trace⟩ := ground_trace_of_signed_images CD ZE i hwD pair words t s
    (by simpa only [sq] using signs)
  have cover : Cr_tree_total_d ZE (fun n => [e.map w,e.map Q,e.map F,i.map T,i.map S].get n) := by
    intro x fx
    have ss := signs x fx
    by_cases mem : E.mem x A
    · exact .inl (ss.1.mpr mem)
    · exact .inr (ss.2.mpr mem)
  exact ⟨Ω,Q,F,oΩ,q,f,α,aδ,K₀,P₀,U₀,low,h,j,i,jg,sq,T,S,R₀,X,gr,trace,signs,
    named_cover_persists C low high g h j jg e ground i sq hw aδ wδ reg sl t s cover⟩
end Ordinary
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
