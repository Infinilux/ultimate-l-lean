import UltimateL_WoodinGHPointNames
import UltimateL_WoodinGHProgramPath

/-! Every internal relation between first digits defines a closed predicate on named inputs. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

set_predicate GhHeadPair / ghHeadPair_m (w z H x y) in M :=
  ⟪∃ i ∈ w, ∃ j ∈ w, rd_entry0_sat_l(z,i,x) ∧ rd_entry0_sat_l(z,j,y) ∧ rd_entry0_sat_l(i,j,H)⟫

include real ad dc th top in
theorem gh_pc_head (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (z H : M.Domain) (hw : M.mem z w) :
    GhPointclass Z w R θ (fun x => GhHeadPair (M := M) w z H (α x) (β x)) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨U,_,b⟩ := nb.1
  obtainₛ A,law := ⟪x ∈ R | ∃ v p, rd_entry0_sat_l(x,v,G) ∧ rd_entry0_sat_l(x,p,U) ∧
    GhHeadPair(w,z,H,v,p)⟫
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),α x,β x,
      (a x xf _).mpr rfl,(b x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,v,p,xv,xp,h⟩
    obtain rfl := (a x xf v).mp xv
    obtain rfl := (b x xf p).mp xp
    exact h
  · intro x xf lim
    obtain ⟨n,nw,left⟩ := gh_named_digit Z real na xf hw
    obtain ⟨m,mw,right⟩ := gh_named_digit Z real nb xf hw
    obtain ⟨e,ew,ne,me⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
    obtain ⟨y,yf,near,i,iw,j,jw,u,v,ij⟩ := lim e ew
    exact ⟨i,iw,j,jw,(left y yf (gh_near_down ne near) i).mpr u,
      (right y yf (gh_near_down me near) j).mpr v,ij⟩

include real ad dc th np zw top in
theorem gh_pc_row (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => GhRowAt Z w N z (α x) (β x) (γ x)) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨H,_,b⟩ := nb.1
  obtain ⟨U,_,c⟩ := ng.1
  obtainₛ A,law := ⟪x ∈ R | ∃ v p q, rd_entry0_sat_l(x,v,G) ∧ rd_entry0_sat_l(x,p,H) ∧
    rd_entry0_sat_l(x,q,U) ∧ GhRowAt(w,N,z,v,p,q)⟫ using J
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),α x,β x,γ x,
      (a x xf _).mpr rfl,(b x xf _).mpr rfl,(c x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,v,p,q,xv,xp,xq,h⟩
    obtain rfl := (a x xf v).mp xv
    obtain rfl := (b x xf p).mp xp
    obtain rfl := (c x xf q).mp xq
    exact h
  · intro x xf lim
    apply gh_row_closed Z real np zw na nb ng x x xf xf
    intro n nw
    obtain ⟨y,yf,near,h⟩ := lim n nw
    exact ⟨y,y,yf,yf,near,near,h⟩

#print axioms gh_pc_head
#print axioms gh_pc_row
end UltimateL.Intro.RankMarker
