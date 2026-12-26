import UltimateL_WoodinGHPointCode

/-! Joint closedness of evaluation and universality for maps in the prefix topology. -/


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

variable (enum : GhSchedule (M := M) w L) (dw : M.mem d w)

include Z in
theorem gh_near_sub (sf : Fn0_d n w s) (sx : M.MemberSubset s x)
    (near : GhNear (M := M) n x y) : M.MemberSubset s y := by
  intro d ds
  obtain ⟨i,ii,v,_,pair⟩ := sf.1 d ds
  obtain ⟨e,q,ey⟩ := (near i ii v).mp ⟨d,pair,sx d ds⟩
  exact J.unique q pair ▸ ey

include real ad dc th top in
set_option maxHeartbeats 1900000 in
theorem gh_pc_closed_run (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => GhClosedRun Z w N L z (α x) (β x) (γ x)) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨H,_,b⟩ := nb.1
  obtain ⟨U,_,c⟩ := ng.1
  obtainₛ A,law := ⟪x ∈ R | ∃ v p q, rd_entry0_sat_l(x,v,G) ∧ rd_entry0_sat_l(x,p,H) ∧
    rd_entry0_sat_l(x,q,U) ∧ GhClosedRun(w,N,L,z,v,p,q)⟫ using J
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),α x,β x,γ x,
      (a x xf _).mpr rfl,(b x xf _).mpr rfl,(c x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,v,p,q,xv,xp,xq,h⟩
    obtain rfl := (a x xf v).mp xv
    obtain rfl := (b x xf p).mp xp
    obtain rfl := (c x xf q).mp xq
    exact h
  · intro x xf lim n s t nw sf sx tf tx i iw j jw k kw u v p
    obtain ⟨a,aw,pin⟩ := gh_named_digit Z real na xf kw
    obtain ⟨b,bw,left⟩ := gh_name_continuous Z real nb xf n nw
    obtain ⟨c,cw,right⟩ := gh_name_continuous Z real ng xf n nw
    obtain ⟨d,dw,ad',bd⟩ := gh_max_nat Z (real.1.isOrdinal K) aw bw
    obtain ⟨e,ew,de,ce⟩ := gh_max_nat Z (real.1.isOrdinal K) dw cw
    obtain ⟨y,yf,near,h⟩ := lim e ew
    have m := gh_near_down de near
    exact (pin y yf (gh_near_down ad' m) z).mpr (h n s t nw sf
      (gh_near_sub Z sf sx (left y yf (gh_near_down bd m))) tf
      (gh_near_sub Z tf tx (right y yf (gh_near_down ce near))) i iw j jw k kw u v p)

def GhResponseTest (w R θ P : M.Domain) : Prop :=
  ∀ {α β γ : M.Domain → M.Domain}, GhRealName (M := M) w α → GhRealName (M := M) w β →
    GhRealName (M := M) w γ → GhPointclass Z w R θ (fun x => GhRun (M := M) P (α x) (β x) (γ x))

include real ad dc th top in
set_option maxHeartbeats 2000000 in
theorem gh_pc_responses : ∃ P, GhResponses (M := M) w R P ∧ GhResponseTest Z w R θ P := by
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨L,_,enum⟩ := gh_schedule Z real.1
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ W,rw := ⟪X ∪ R⟫
  obtainₛ P,_rel,read := ⟪u,y ∈ W | ∃ c ∈ R, ∃ x ∈ R,
    kpair0_sat_l(u,c,x) ∧ GhClosedRun(w,N,L,z,c,x,y)⟫ using J
  have law c (cr : M.mem c R) x (xr : M.mem x R) y (yr : M.mem y R) :
      GhRun (M := M) P c x y ↔ GhClosedRun Z w N L z c x y := by
    constructor
    · rintro ⟨u,p,uy⟩
      obtain ⟨_,_,_,_,_,_,q,val⟩ := (read u y).mp uy
      obtain ⟨rfl,rfl⟩ := J.injective p q
      exact val
    · intro val
      obtain ⟨u,p⟩ := J.total c x
      exact ⟨u,p,(read u y).mpr ⟨(rw u).mpr (.inl ((prod u).mpr ⟨c,cr,x,xr,p⟩)),
        (rw y).mpr (.inr yr),c,cr,x,xr,p,val⟩⟩
  refine ⟨P,?_,?_⟩
  · intro f map
    obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
    obtain ⟨H,guard⟩ := gh_map_pair Z real idx map
    obtain ⟨c,cr,h⟩ := gh_code_closed_pair Z real np zero zw enum H
    exact ⟨c,cr,fun x y xr yr => (law c cr x xr y yr).trans ((h x y).trans
      (guard x y (fn0_of_function_l K ((real.2 x).mp xr)) (fn0_of_function_l K ((real.2 y).mp yr))))⟩
  · intro α β γ na nb ng
    refine gh_pc_congr Z (gh_pc_closed_run Z real ad dc th top
      (N := N) (L := L) (z := z) na nb ng) ?_
    intro x xf
    have rr {u : M.Domain → M.Domain} (h : GhRealName (M := M) w u) :=
      (real.2 _).mpr (fn0_function_l K (h.2.2 x xf))
    exact (law _ (rr na) _ (rr nb) _ (rr ng)).symm

#print axioms gh_near_sub
#print axioms gh_pc_closed_run
#print axioms gh_pc_responses
end UltimateL.Intro.RankMarker
