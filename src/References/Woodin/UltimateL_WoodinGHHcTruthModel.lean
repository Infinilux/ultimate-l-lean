import UltimateL_WoodinGHHcTruthSpace

/-! Read arbitrary original object-language formulas over the
actual HC structure and transfer its native ordinal definitions. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {Y a b w H R L q h i k u x y z c : M.Domain}
variable (real : Baire_d J w R)
variable (hc : ∀ y, M.mem y H ↔ Kh_counted_d w y)

include Z hc in
set_option maxHeartbeats 1400000 in
theorem gh_hc_space_formula (ne : Nonempty {z // M.mem z H})
    {k} (φ : Formula 1 k) (cl : φ.FreeClosed) (ρ : Env (rt_model_l H ne) k) :
    Kh_truth_d R (Kh_counted_d w) (Kh_form_m.of_formula_l φ cl) (fun i => (ρ.bound i).val) ↔
      Formula.satisfies ρ φ := by
  obtain ⟨u⟩ := ne
  obtain ⟨c,Y,model,read⟩ := smdl_membership_l J Z ⟨u.val,u.property⟩
  have src : Smem_d J c H Y := ⟨model,read⟩
  have same : Kh_counted_d w = (fun y => M.mem y H) := funext fun y => propext (hc y).symm
  rw [same,smem_formula_l J src _ φ ρ]
  exact kh_smem_truth_l J Z.1 R src (gh_hc_space_transitive hc) φ cl ⟨ρ.bound,ρ.free⟩

variable (ψ : Formula 1 2) (cl : ψ.FreeClosed)
local_alias "Source" => Kh_form_m.of_formula_l ψ cl

include real hc in
set_option maxHeartbeats 2000000 in
theorem gh_hc_space_defines (root : GhNativeRootDecoder (M:=M) H x ψ) :
    ∃ q, M.IsOrdinal q ∧ M.CardinalLessOrEqual J q w ∧ GhHcDefines (M:=M) Source w R q x := by
  obtain ⟨xh,raw⟩ := root
  let ne : Nonempty {z // M.mem z H} := ⟨⟨x,xh⟩⟩
  let L := rt_model_l H ne
  let a : L.Domain := ⟨x,xh⟩
  have tr := gh_hc_space_transitive hc
  obtain ⟨q,ord,law⟩ := (gh_raw_od_model_truth L a ψ cl).mp raw
  have oq : M.IsOrdinal q.val := (KP.ord0_sat_l K _ .newest).mp
    ((rt_model_delta_l tr ne (KP.ord0_delta_l .newest) (ja_env_l q)).mp ord)
  refine ⟨q.val,oq,(gh_hc_space_ord Z real.1 hc oq).mp q.property,fun y yr => ?_⟩
  let b : L.Domain := ⟨y,gh_hc_space_reals Z real hc y yr⟩
  let η : Env L 2 := ⟨Fin.cases b (fun _ => q),fun _ => q⟩
  have same : (fun i => (η.bound i).val) = (fun i => [y,q.val].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  refine (Iff.of_eq (congrArg (Kh_truth_d R (Kh_counted_d w) Source) same.symm)).trans ?_
  refine (gh_hc_space_formula Z hc ne ψ cl η).trans ((law b).trans ?_)
  exact ⟨fun h => congrArg Subtype.val ((rt_model_ext_l Z.1 tr ne).eq_of_same_members b a h),
    fun h => by rw [show b = a from Subtype.ext h]; exact fun _ => Iff.rfl⟩

#print axioms gh_hc_space_formula
#print axioms gh_hc_space_defines
end UltimateL.Intro.RankMarker
