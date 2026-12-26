import UltimateL_WoodinGHTreeUniform
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinGHFiniteModulus

/-! The branch relation after continuous pullback is closed in the argument and the ordinal witness. A common finite bound is taken internally. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}

variable {p : M.Domain} (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (cont : Map (M := M) w R f)

set_predicate GhPullFiber / ghPullFiber_m (w p Q T f l c x t) in M using J :=
  ⟪Fn0_d(w,w,x) ∧ Fn0_d(w,p,t) ∧ ∃ b, rd_entry0_sat_l(x,b,f) ∧
    GhPlayBranch(w,p,Q,T,b,t) ∧ Re_d(l,x,c)⟫

include real cont in
set_option maxHeartbeats 1900000 in
theorem gh_pull_closed (lf : M.IsSetFunctionFromTo J l w w) (cr : M.mem c R)
    (xf : Fn0_d w w x) (tf : Fn0_d w p t)
    (near : ∀ n, M.mem n w → ∃ y u, GhPullFiber Z w p Q T f l c y u ∧
      GhAgree n x y ∧ GhAgree n t u) :
    GhPullFiber Z w p Q T f l c x t := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have fn := (gh_continuous_iff_prefix_map Z real idx).mpr cont
  obtain ⟨b,br,xb⟩ := fn.1.2.2 x ((real.2 x).mpr (fn0_function_l K xf))
  refine ⟨xf,tf,b,xb,⟨fn0_of_function_l K ((real.2 _).mp br),tf,?_⟩,
    ((real.2 c).mp cr).1.1,?_⟩
  · intro n nw s v sf sb vf vt
    obtain ⟨a,ai,ax,mod⟩ := fn.2 x b s xb ((idx s).mpr ⟨n,nw,fn0_function_l K sf⟩) sb
    obtain ⟨m,mw,af⟩ := (idx a).mp ai
    obtain ⟨k,kw,mk,nk⟩ := gh_max_nat Z (real.1.isOrdinal K) mw nw
    obtain ⟨y,u,⟨yf,uf,h,yh,⟨_,_,run⟩,_⟩,xy,tu⟩ := near k kw
    have ay := gh_agree_cut Z (fn0_of_function_l K af) xf yf ax
      (fun i hi j => (xy i (mk i hi) j).symm)
    exact run n nw s v sf (mod y h yh ay) vf
      (gh_agree_cut Z vf tf uf vt (fun i hi j => (tu i (nk i hi) j).symm))
  intro i a
  constructor
  · intro ia
    have iw := ((real.2 c).mp cr).input_mem_of_pairMember ia
    obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
    obtain ⟨m,suc,mw⟩ := real.1.1.2 j jw
    obtain ⟨y,u,⟨_,_,_,_,_,re⟩,xy,_⟩ := near m mw
    obtain ⟨k,ik,ka⟩ := (re.2 i a).mp ia
    obtain rfl := lf.1.2 _ _ _ ij ik
    exact ⟨j,ij,(xy j suc.predecessor_mem a).mpr ka⟩
  · rintro ⟨j,ij,ja⟩
    obtain ⟨m,suc,mw⟩ := real.1.1.2 j (xf.bound_l ja).1
    obtain ⟨y,u,⟨_,_,_,_,_,re⟩,xy,_⟩ := near m mw
    exact (re.2 i a).mpr ⟨j,ij,(xy j suc.predecessor_mem a).mp ja⟩

#print axioms gh_pull_closed
end UltimateL.Intro.RankMarker
