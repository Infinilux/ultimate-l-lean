import ColumnZhuNamedQuery
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}

noncomputable def zhuForceMatrix (φ:Formula 1 4) : Formula 1 8 :=
  qs_force_m φ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)

@[simp] theorem zhuForceMatrix_closed {φ:Formula 1 4} (hc:φ.FreeClosed) : (zhuForceMatrix φ).FreeClosed :=
  qs_force_closed_l hc _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

section
variable (φ:Formula 1 4) (hc:φ.FreeClosed)
set_predicate ZhuForceQuery / zhu_force_query_m (B Q T σ w a τ b p) in M using φ,hc :=
  ⟪lr_rel_anchor_sat_l[⟨zhuForceMatrix φ,zhuForceMatrix_closed hc⟩] (B,rowₛ[Q,T,σ,w,a,τ,b,p])⟫
end
variable (Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000


include Z in
theorem zhu_force_query_exact {c B L:M.Domain} (φ:Formula 1 4) (hc:φ.FreeClosed)
    (src:Smem_d I c B L) (tr:M.TransitiveSet B)
    (native:(smdl_structure_l I (R:=L) src.1.2.1).Models ZF)
    (Q T σ w a τ b p:(smdl_structure_l I (R:=L) src.1.2.1).Domain) :
    ZhuForceQuery φ hc B Q.val T.val σ.val w.val a.val τ.val b.val p.val ↔
      Qs_force_d φ Q T σ w a τ b p := by
  let N:=smdl_structure_l I (R:=L) src.1.2.1
  let ρ:Env N 8:=⟨fun i=>[Q,T,σ,w,a,τ,b,p].get i,fun _=>Q⟩
  unfold ZhuForceQuery
  let ξ:Env M 9:=⟨Fin.cases B (Subtype.val ∘ ρ.bound),fun _=>B⟩
  let arg:Fin 8→Term 9:=fun i=>.bound i.succ
  have v : (fun i=>(arg i).eval ξ) = (Surface.sp_cons Q.val (Surface.sp_cons T.val (Surface.sp_cons σ.val (Surface.sp_cons w.val (Surface.sp_cons a.val (Surface.sp_cons τ.val (Surface.sp_cons b.val (Surface.sp_cons p.val Fin.elim0)))))))) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))))) i
  rw [←v]
  refine (lr_rel_anchor_sat_l ⟨_,zhuForceMatrix_closed hc⟩ ξ (.bound 0) arg).symm.trans ?_
  refine (lr_rel_decode_l I src.1 src.2 tr _ (zhuForceMatrix_closed hc) ρ ξ (.bound 0) arg rfl (fun _=>rfl)).trans ?_
  exact qs_force_sat_l native.1 hc ρ _ _ _ _ _ _ _ _

#print axioms zhu_force_query_exact
end YesMetaZFC.SetTheory.Stationary
