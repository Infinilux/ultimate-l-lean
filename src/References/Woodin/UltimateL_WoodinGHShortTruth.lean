import UltimateL_WoodinGHCutSupport

/-! Internal Tarski equations agree on any subspace of assignments
closed under single-coordinate changes. No external induction on formula codes. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H G P R i j n r s m k c e f g u v x y z p q t l α : M.Domain}

def GhStableSpace (w X D : M.Domain) : Prop :=
  ∀ f, M.mem f D → M.IsSetFunctionFromTo J f w X ∧
    ∀ i, M.mem i w → ∀ x, M.mem x X → ∀ g, Senv_update_d J f i x g → M.mem g D

variable (cl : GhStableSpace Z w X D) (sub : M.MemberSubset D E)
    (pr : Sfm_d J w n F) (left : Seval_d J X R D F n G) (right : Seval_d J X R E F n H)

include cl sub pr left right in
set_option maxHeartbeats 1400000 in
theorem gh_short_semantics_step
    (prev : ∀ i, M.mem i r → ∀ f, M.mem f D →
      (Ssat_d J X R D F n i f ↔ Ssat_d J X R E F n i f))
    (rc : Rd_entry_d r c F) (fd : M.mem f D) :
    Ssat_d J X R D F n r f ↔ Ssat_d J X R E F n r f := by
  have fe := sub f fd
  rcases pr.2.2 r c rc with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,j,op,iw,jr⟩
  · rw [ssat_op_l J Z pr left rc 0 op f,ssat_op_l J Z pr right rc 0 op f,
      and_iff_right fd,and_iff_right fe]
    rfl
  · rw [ssat_op_l J Z pr left rc 1 op f,ssat_op_l J Z pr right rc 1 op f,
      and_iff_right fd,and_iff_right fe]
    rfl
  · rw [ssat_nor_l J Z pr left rc op fd,ssat_nor_l J Z pr right rc op fe,
      prev i ir f fd,prev j jr f fd]
  rw [ssat_exists_l J Z pr left rc op fd,ssat_exists_l J Z pr right rc op fe]
  exact exists_congr fun x => exists_congr fun g => and_congr_right fun xx =>
    and_congr_right fun up => prev j jr g ((cl f fd).2 i iw x xx g up)

include cl sub pr left right in
set_option maxHeartbeats 2100000 in
theorem gh_short_semantics (rn : M.mem r n) (fd : M.mem f D) :
    Ssat_d J X R D F n r f ↔ Ssat_d J X R E F n r f := by
  obtainₛ Q,bad := ⟪i ∈ n | ¬ ∀ h ∈ D, ssat_sat_l(X,R,D,F,n,i,h) ↔ ssat_sat_l(X,R,E,F,n,i,h)⟫ using J
  apply Classical.byContradiction
  intro no
  obtain ⟨j,jq,mn⟩ := KP.mem_minimal_exists_d K ⟨r,(bad r).mpr ⟨rn,fun h => no (h f fd)⟩⟩
  obtain ⟨jn,err⟩ := (bad j).mp jq
  obtain ⟨c,jc⟩ := (pr.2.1.2.2 j).mp jn
  apply err
  intro g gd
  refine gh_short_semantics_step Z cl sub pr left right ?_ jc gd
  intro i ij z zd
  exact Classical.byContradiction fun h =>
    mn i ((bad i).mpr ⟨pr.2.1.1.transitive j jn i ij,fun p => h (p z zd)⟩) ij

#print axioms gh_short_semantics_step
#print axioms gh_short_semantics
end UltimateL.Intro.RankMarker
