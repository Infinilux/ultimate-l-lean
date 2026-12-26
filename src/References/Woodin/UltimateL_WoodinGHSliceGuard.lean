import UltimateL_WoodinGHSliceClosed
import UltimateL_WoodinGHPointLogic

/-! A projection along the closed graph of lookup and pairing. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → Prop}
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded Pmax
variable {N z : M.Domain} (np : Npair_d J w N) (onp : Od_d N) (zw : M.mem z w)
    {l r s a b u : M.Domain → M.Domain}
    (sn : GhRealName (M := M) w s) (an : GhRealName (M := M) w a)
    (bn : GhRealName (M := M) w b) (coord : GhCoordinates (M := M) w l r)

set_predicate GhReadGuard / ghReadGuard_m (w N z S U V L H x y) in M using Z, J, Z.1 :=
  ⟪∃ s b a v, rd_entry0_sat_l(x,s,S) ∧ rd_entry0_sat_l(x,b,U) ∧ rd_entry0_sat_l(x,a,V) ∧
    rd_entry0_sat_l(y,v,L) ∧ rd_entry0_sat_l(y,a,H) ∧ GhRowAt(w,N,z,s,b,v)⟫

include real ad dc th np zw sn an bn coord in
set_option maxHeartbeats 2500000 in
theorem gh_slice_guard (op : GhPointclass Z w R θ test) :
    GhPointclass Z w R θ (fun x => ∃ y, Fn0_d w w y ∧
      (GhRowAt Z w N z (s x) (b x) (l y) ∧ a x = r y) ∧ test y) := by
  obtain ⟨S,_,rs⟩ := sn.1
  obtain ⟨U,_,ru⟩ := bn.1
  obtain ⟨V,_,rv⟩ := an.1
  obtain ⟨L,_,rl⟩ := coord.1.1
  obtain ⟨H,_,rh⟩ := coord.2.1.1
  obtainₛ B,_rel,rd := ⟪x,y ∈ R | GhReadGuard(w,N,z,S,U,V,L,H,x,y)⟫ using J
  refine gh_pc_closed_ex Z real ad dc th (H := B) ?_ ?_ op
  · intro x y xf yf
    refine (rd x y).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),
      (real.2 y).mpr (fn0_function_l K yf),s x,b x,a x,l y,(rs x xf _).mpr rfl,
      (ru x xf _).mpr rfl,(rv x xf _).mpr rfl,(rl y yf _).mpr rfl,(rh y yf _).mpr h.2,h.1⟩⟩
    rintro ⟨_,_,d,e,i,j,xd,xe,xi,yj,yi,m⟩
    obtain rfl := (rs x xf d).mp xd
    obtain rfl := (ru x xf e).mp xe
    obtain rfl := (rv x xf i).mp xi
    obtain rfl := (rl y yf j).mp yj
    exact ⟨m,(rh y yf _).mp yi⟩
  · intro x y xf yf h
    constructor
    · apply gh_row_closed Z real np zw sn bn coord.1 x y xf yf
      intro n nw
      obtain ⟨u,v,uf,vf,p,q,k,_⟩ := h n nw
      exact ⟨u,v,uf,vf,p,q,k⟩
    · apply gh_names_closed Z real.1 an.2.1 coord.2.1.2.1 x y xf yf
      intro n nw
      obtain ⟨u,v,uf,vf,p,q,_,k⟩ := h n nw
      exact ⟨u,v,uf,vf,p,q,k⟩

#print axioms gh_slice_guard
end UltimateL.Intro.RankMarker
