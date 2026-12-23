import UltimateL_WoodinGHSliceClosed
import UltimateL_WoodinGHPointLogic

/-! Testing one digit of the graph of the proposed diagonal real. -/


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

set_predicate GhBitAt / ghBitAt_m (w N z u b) in M using Z, J :=
  ⟪∃ k ∈ w, rd_entry0_sat_l(z,k,b) ∧ GhBit(w,N,u,k)⟫

set_predicate GhReadBit / ghReadBit_m (w N z S U x y) in M using Z, J, Z.1 :=
  ⟪∃ u b, rd_entry0_sat_l(x,u,S) ∧ rd_entry0_sat_l(x,b,U) ∧ GhBitAt(w,N,z,u,b) ∧ GhEqual(y,y)⟫

include real np zw sn bn in
theorem gh_bit_closed :
    GhPairClosed (M := M) w (fun x _ => GhBitAt Z w N z (s x) (b x)) := by
  intro x y xf _ h
  have bf := bn.2.2 x xf
  obtain ⟨k,kw,head⟩ := bf.2.1 z zw
  obtain ⟨n,nw,pin⟩ := gh_named_digit Z real bn xf zw
  obtain ⟨i,j,iw,jw,p⟩ := np_surj_l J np kw
  obtain ⟨m,mw,src⟩ := gh_named_digit Z real sn xf iw
  obtain ⟨d,dw,nd,md⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
  obtain ⟨v,_,vf,_,near,_,l,_,head',a,_,t,_,q,at'⟩ := h d dw
  obtain rfl := (fn0_function_l K bf).1.2 z k l head ((pin v vf (gh_near_down nd near) l).mpr head')
  obtain ⟨rfl,rfl⟩ := np_injective_l J np p q
  exact ⟨k,kw,head,i,iw,j,jw,p,(src v vf (gh_near_down md near) j).mpr at'⟩

include real ad dc th np zw sn bn in
set_option maxHeartbeats 1800000 in
theorem gh_slice_bit (op : GhPointclass Z w R θ test) :
    GhPointclass Z w R θ (fun x => GhBitAt Z w N z (s x) (b x)) := by
  obtain ⟨S,_,rs⟩ := sn.1
  obtain ⟨U,_,ru⟩ := bn.1
  obtainₛ B,_rel,rd := ⟪x,y ∈ R | GhReadBit(w,N,z,S,U,x,y)⟫ using J
  have law x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
      Rd_entry_d x y B ↔ GhBitAt Z w N z (s x) (b x) := by
    refine (rd x y).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),
      (real.2 y).mpr (fn0_function_l K yf),s x,b x,(rs x xf _).mpr rfl,
      (ru x xf _).mpr rfl,h,rfl⟩⟩
    rintro ⟨_,_,i,j,xi,xj,m,_⟩
    obtain rfl := (rs x xf i).mp xi
    obtain rfl := (ru x xf j).mp xj
    exact m
  have yes := gh_pc_true Z real ad dc th op
  apply gh_pc_congr Z (gh_pc_closed_ex Z real ad dc th law
    (gh_bit_closed Z real np zw sn bn) yes)
  exact fun x xf => ⟨fun ⟨_,_,m,_⟩ => m,fun m => ⟨x,xf,m,trivial⟩⟩

#print axioms gh_bit_closed
#print axioms gh_slice_bit
end UltimateL.Intro.RankMarker
