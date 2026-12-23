import UltimateL_WoodinGHWilsonTree

/-! A branch with prescribed even coordinates is a closed condition
on the pair consisting of the real and the ordinal sequence. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable {I p v t u l h : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (split : GhDigits Z w l h)

include hw pair space in
theorem gh_play_projects_real (branch : GhPlayBranch (M := M) w p Q T x y) :
    Tp_projection_d J w w Q H T x := by
  obtain ⟨xf,yf,path⟩ := branch
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair xf yf
  refine (tp_zip_branch_l Z pair xf).mpr ⟨y,q,yf,qf,zip,?_⟩
  rw [tree_branch_l J Z hw space (fn0_function_l K qf)]
  intro n nw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
  obtain ⟨u,uf,uc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
  have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
  have uy := (ds_restrict_iff_l J uf (fn0_function_l K yf).1).mp uc
  have a := fn0_of_function_l K sf
  have b := fn0_of_function_l K uf
  obtain ⟨r,rt,rf,z⟩ := path n nw s u a sx b uy
  exact ⟨r,rt,(ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K qf).1).mpr
    ((Td_zip_d.subset_l Z a b rf z zip).mpr ⟨sx,uy⟩)⟩

set_predicate GhTreeFiber / ghTreeFiber_m (w p Q T l c x t) in M using J :=
  ⟪GhPlayBranch(w,p,Q,T,x,t) ∧ Re_d(l,x,c)⟫

include real in
theorem gh_fiber_closed (lf : M.IsSetFunctionFromTo J l w w) (cr : M.mem c R)
    (xf : Fn0_d w w x) (tf : Fn0_d w p t)
    (near : ∀ n, M.mem n w → ∃ y u, GhTreeFiber Z w p Q T l c y u ∧
      GhAgree n x y ∧ GhAgree n t u) :
    GhTreeFiber Z w p Q T l c x t := by
  refine ⟨⟨xf,tf,?_⟩,((real.2 c).mp cr).1.1,?_⟩
  · intro n nw s v sf sx vf vt
    obtain ⟨y,u,⟨⟨yf,uf,run⟩,_⟩,xy,tu⟩ := near n nw
    exact run n nw s v sf (gh_agree_cut Z sf xf yf sx (fun i hi a => (xy i hi a).symm))
      vf (gh_agree_cut Z vf tf uf vt (fun i hi a => (tu i hi a).symm))
  intro i a
  constructor
  · intro ia
    have iw := ((real.2 c).mp cr).input_mem_of_pairMember ia
    obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
    obtain ⟨m,suc,mw⟩ := real.1.1.2 j jw
    obtain ⟨y,u,⟨_,re⟩,xy,_⟩ := near m mw
    obtain ⟨k,ik,ka⟩ := (re.2 i a).mp ia
    obtain rfl := lf.1.2 _ _ _ ij ik
    exact ⟨j,ij,(xy j suc.predecessor_mem a).mpr ka⟩
  · rintro ⟨j,ij,ja⟩
    obtain ⟨m,suc,mw⟩ := real.1.1.2 j (xf.bound_l ja).1
    obtain ⟨y,u,⟨_,re⟩,xy,_⟩ := near m mw
    exact (re.2 i a).mpr ⟨j,ij,(xy j suc.predecessor_mem a).mp ja⟩

#print axioms gh_play_projects_real
#print axioms gh_fiber_closed
end UltimateL.Intro.RankMarker
