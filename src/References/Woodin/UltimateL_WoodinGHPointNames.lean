import UltimateL_WoodinGHPointLogic
import UltimateL_WoodinGHSliceClosed

/-! Pointclass substitution and quantification with continuously varying real names. -/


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

def GhUnaryClosed (w : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∀ x, Fn0_d w w x → (∀ n, M.mem n w → ∃ v, Fn0_d w w v ∧
    GhNear (M := M) n x v ∧ test v) → test x

def GhBinaryTest (w R θ : M.Domain) (test : M.Domain → M.Domain → Prop) : Prop :=
  ∀ {α β : M.Domain → M.Domain}, GhRealName (M := M) w α → GhRealName (M := M) w β →
    GhPointclass Z w R θ (fun x => test (α x) (β x))

include real ad dc th top in
theorem gh_pc_closed (read : ∀ x, Fn0_d w w x → (M.mem x A ↔ h x))
    (cl : GhUnaryClosed (M := M) w h) : GhPointclass Z w R θ h := by
  obtainₛ H,_rel,b := ⟪x,y ∈ R | x ∈ A⟫ using J
  have law x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) : Rd_entry_d x y H ↔ h x :=
    (b x y).trans ((and_iff_right ((real.2 _).mpr (fn0_function_l K xf))).trans
      ((and_iff_right ((real.2 _).mpr (fn0_function_l K yf))).trans (read x xf)))
  have fixed : GhPairClosed (M := M) w (fun x _ => h x) := by
    intro x y xf _ lim
    apply cl x xf
    intro n nw
    obtain ⟨v,_,vf,_,near,_,h⟩ := lim n nw
    exact ⟨v,vf,near,h⟩
  exact gh_pc_congr Z (gh_pc_closed_ex Z real ad dc th law fixed top) fun x xf =>
    ⟨fun ⟨_,_,hit,_⟩ => hit,fun hit => ⟨x,xf,hit,trivial⟩⟩

include real ad dc th in
theorem gh_pc_subst (na : GhRealName (M := M) w α) (yes : GhPointclass Z w R θ h) :
    GhPointclass Z w R θ (fun x => h (α x)) := by
  obtain ⟨G,_,read⟩ := na.1
  have op := gh_pc_closed_ex Z real ad dc th (fun x y xf _ => read x xf y)
    (gh_graph_closed Z real.1 na.2.1) yes
  exact gh_pc_congr Z op fun x xf =>
    ⟨fun ⟨_,_,eq,h⟩ => eq ▸ h,fun h => ⟨_,na.2.2 x xf,rfl,h⟩⟩

include real ad dc th top in
theorem gh_pc_eq (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => α x = β x) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨H,_,b⟩ := nb.1
  obtainₛ A,get := ⟪x ∈ R | ∃ v, rd_entry0_sat_l(x,v,G) ∧ rd_entry0_sat_l(x,v,H)⟫
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    exact (get x).trans ⟨fun ⟨_,v,p,q⟩ => ((a x xf v).mp p).symm.trans ((b x xf v).mp q),
      fun e => ⟨(real.2 _).mpr (fn0_function_l K xf),α x,(a x xf _).mpr rfl,(b x xf _).mpr e⟩⟩
  · intro x xf lim
    apply gh_names_closed Z real.1 na.2.1 nb.2.1 x x xf xf
    intro n nw
    obtain ⟨u,uf,near,eq⟩ := lim n nw
    exact ⟨u,u,uf,uf,near,near,eq⟩

include real ad dc th top in
theorem gh_pc_const (na : GhRealName (M := M) w α) (a : M.Domain) :
    GhPointclass Z w R θ (fun x => α x = a) := by
  obtain ⟨G,_,b⟩ := na.1
  obtainₛ A,get := ⟪x ∈ R | rd_entry0_sat_l(x,a,G)⟫
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    exact (get x).trans ((and_iff_right ((real.2 _).mpr (fn0_function_l K xf))).trans
      ((b x xf a).trans eq_comm))
  · intro x xf lim
    apply Z.1.eq_of_same_members
    intro i
    obtain ⟨n,nw,pin⟩ := na.2.1 x xf i
    obtain ⟨y,yf,near,eq⟩ := lim n nw
    exact eq ▸ pin y yf near

#print axioms gh_pc_closed
#print axioms gh_pc_subst
#print axioms gh_pc_eq
#print axioms gh_pc_const
end UltimateL.Intro.RankMarker
