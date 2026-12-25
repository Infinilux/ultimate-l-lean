import UltimateL_Woodin44ODLocalChoice
import YesMetaZFC.Model.Forcing.Ground.CountableDense

/-! In the original ambient model choose a single second coordinate generic
over the entire local L[S,d]. Thus it can meet slices associated to any
of the local point-generics, although these slices need not be in HOD[S]. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive LargeCardinal UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M L : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z
theorem gh_cj_code_order {p X I₀ : M.Domain} (codes : GhCjCodePool Z p X I₀) :
    ∃ S, (∀ i j, Entry_d M i j S ↔
      M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j) ∧ Cond_order_d M I₀ S I₀ := by
  obtainₛ S,_rel,read := ⟪i, j ∈ I₀ | GhCjStronger(p,i,j)⟫ using J
  refine ⟨S,read,?_,?_,?_⟩
  · intro i ii
    obtain ⟨A,_,ai⟩ := (codes i).mp ii
    exact (read i i).mpr ⟨ii,ii,A,A,ai,ai,fun _ h => h⟩
  · intro i j k ii _ kk ij jk
    obtain ⟨A,B,ai,bj,s₁⟩ := ((read i j).mp ij).2.2
    obtain ⟨B',C,bj',ck,s₂⟩ := ((read j k).mp jk).2.2
    obtain rfl : B'=B := ob_eval_unique_l J Z bj'.1 bj.1
    exact (read i k).mpr ⟨ii,kk,A,C,ai,ck,fun x h => s₂ x (s₁ x h)⟩
  · intro i _ hi
    exact (KP.mem_irrefl_d K I₀ ((read i I₀).mp hi).2.1).elim

/-- No enumeration of an external universe: every local dense subset of
I₀ lies in its local powerset. That family is counted in the ambient AD
model by thin powersets, and internal DC supplies a real set H through q. -/
theorem gh_cj_common_second_generic (CL : L.Models ZFC) (e : FullMap L M)
    {v I₀ S q : L.Domain} (ov : L.IsOmega v) (O : Cond_order_d L I₀ S I₀)
    (iq : L.mem q I₀) {w R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (sm : M.CardinalLessOrEqual J (e.map I₀) w) :
    ∃ H, M.mem (e.map q) H ∧ M.MemberSubset H (e.map I₀) ∧
      Generic_d L I₀ S I₀ (fun i => M.mem (e.map i) H) := by
  let W := ZFC.models_zf_l CL
  let I := kp_pair_l (ZF.modelsKP W)
  obtain ⟨F,ls⟩ := dense_family_l W I₀ S I₀
  obtain ⟨α,oa,well⟩ := gh_cj_local_wellordered Z CL e F
  have each y (yf : M.mem y (e.map F)) : M.MemberSubset y (e.map I₀) := by
    obtain ⟨d,df,rfl⟩ := (e.full F y).mp yf
    intro t td
    obtain ⟨a,ad',rfl⟩ := (e.full d t).mp td
    exact e.mem.mpr (((ls d).mp df).1 a ad').1
  have count := gh_larson_thin_power_countable Z real sm each oa well
    (fun T β ob tβ tr => gh_larson_AD_wellorderable_real_codes_countable Z real ad dc ob tβ tr)
  have o := image_omega_kp_l e.map e.inj e.full W K ov
  have eq : e.map v=w := o.eq_l Z.1 real.1
  exact gg_countable_dense_l (ZF.modelsKP W) Z e.map e.inj e.full O ls o
    (eq.symm ▸ dc) (eq.symm ▸ count) iq (fun h => KP.mem_irrefl_d (ZF.modelsKP W) I₀ (h ▸ iq))

#print axioms gh_cj_code_order
#print axioms gh_cj_common_second_generic
end UltimateL.Intro.RankMarker

