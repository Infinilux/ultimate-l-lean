import UltimateL_WoodinGHAnchorProtected
import UltimateL_WoodinGHPointPairs
import UltimateL_WoodinGHMembershipTest
import UltimateL_WoodinGHGuardedFlip
/-! Native pairing and membership are homogeneous tests, including the
nondiscrete real names. The projection witness for membership is a name
in the enumerated transitive digit range. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g C : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ)
variable {α β γ t l r : M.Domain → M.Domain} (co : GhCoordinates (M := M) w l r)
    (top : GhPointclass Z w R θ (fun _ => True))
include real ad dc th in
theorem gh_pc_unconditional_top : GhPointclass Z w R θ (fun _ => True) := by
  obtain ⟨o,empty,_⟩ := real.1.1.1
  exact gh_pc_true Z real ad dc th (h := fun x => M.mem x o) ⟨o,gh_presented_empty Z real ad dc th empty,
    fun _ _ => Iff.rfl⟩

include real ad dc th top in
theorem gh_pc_named_membership (labels : GhLabels (M := M) w C t)
    (a : GhName (M := M) w C α) (b : GhName (M := M) w C β) :
    GhPointclass Z w R θ (fun x => M.mem (α x) (β x)) := by
  obtain ⟨G,_,u⟩ := a.1
  obtain ⟨B,_,v⟩ := b.1
  obtain ⟨T,_,r⟩ := labels.1.1
  obtainₛ H,_rel,rd := ⟪x,y ∈ R | GhNameMember(G,B,T,x,y)⟫ using J
  have law x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
      Rd_entry_d x y H ↔ α x = t y ∧ M.mem (t y) (β x) := by
    refine (rd x y).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),
      (real.2 y).mpr (fn0_function_l K yf),t y,β x,(u x xf _).mpr h.1.symm,
      (v x xf _).mpr rfl,(r y yf _).mpr rfl,h.2⟩⟩
    rintro ⟨_,_,i,j,xi,xj,yi,h⟩
    obtain rfl := (u x xf i).mp xi
    obtain rfl := (v x xf j).mp xj
    have eq := (r y yf _).mp yi
    exact ⟨eq,eq ▸ h⟩
  apply gh_pc_congr Z (gh_pc_closed_ex Z real ad dc th law
    (gh_member_closed Z real.1 a.2.1 b.2.1 labels.2.1) top)
  intro x xf
  refine ⟨fun ⟨_,_,⟨eq,h⟩,_⟩ => eq.symm ▸ h,?_⟩
  intro h
  obtain ⟨y,yf,eq⟩ := labels.2.2 _ (b.2.2 x xf _ h)
  exact ⟨y,yf,⟨eq.symm,eq.symm ▸ h⟩,trivial⟩

include real ad dc th top in
theorem gh_pc_name_pair (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (nc : GhRealName (M := M) w γ) (f g : M.Domain) :
    GhPointclass Z w R θ (fun x => GhCodePair w f g (α x) (β x) (γ x)) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨H,_,b⟩ := nb.1
  obtain ⟨T,_,c⟩ := nc.1
  obtainₛ A,law := ⟪x ∈ R | ∃ u v h, rd_entry0_sat_l(x,u,G) ∧ rd_entry0_sat_l(x,v,H) ∧
    rd_entry0_sat_l(x,h,T) ∧ GhCodePair(w,f,g,u,v,h)⟫
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun p => ⟨(real.2 x).mpr (fn0_function_l K xf),α x,β x,γ x,
      (a x xf _).mpr rfl,(b x xf _).mpr rfl,(c x xf _).mpr rfl,p⟩⟩
    rintro ⟨_,u,v,h,xu,xv,xh,p⟩
    exact (a x xf u).mp xu ▸ (b x xf v).mp xv ▸ (c x xf h).mp xh ▸ p
  · intro x xf lim
    refine ⟨nc.2.2 x xf,?_⟩
    intro i iw j jw k kw p pw ij ik ip
    obtain ⟨n,nw,stableA⟩ := gh_named_digit Z real na xf iw
    obtain ⟨m,mw,stableB⟩ := gh_named_digit Z real nb xf iw
    obtain ⟨s,sw,stableC⟩ := gh_named_digit Z real nc xf iw
    obtain ⟨e,ew,ne,me⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
    obtain ⟨q,qw,eq',sq⟩ := gh_max_nat Z (real.1.isOrdinal K) ew sw
    obtain ⟨y,yf,near,hp⟩ := lim q qw
    exact hp.2 i iw j jw k kw p pw
      ((stableA y yf (gh_near_down ne (gh_near_down eq' near)) j).mp ij)
      ((stableB y yf (gh_near_down me (gh_near_down eq' near)) k).mp ik)
      ((stableC y yf (gh_near_down sq near) p).mp ip)

include real ad dc th co top in
theorem gh_pc_name_tag (na : GhRealName (M := M) w α) (nc : GhRealName (M := M) w γ)
    (f g h : M.Domain) (hr : M.mem h R) :
    GhPointclass Z w R θ (fun x => GhCodePair w f g (α x) h (γ x)) := by
  have op := gh_pc_ex Z real ad dc th co (body := fun x y => y = h ∧ GhCodePair w f g (α x) y (γ x))
    (gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top co.2.1 h)
      (gh_pc_name_pair Z real ad dc th top (gh_real_comp Z real na co.1) co.2.1
        (gh_real_comp Z real nc co.1) f g))
  apply gh_pc_congr Z op
  exact fun _ _ => ⟨fun ⟨_,_,eq,q⟩ => eq ▸ q,fun q => ⟨h,hr,rfl,q⟩⟩

include real ad dc th co top in
theorem gh_pc_paired_image {Q : M.Domain → M.Domain → Prop} (pc : GhBinaryTest Z w R θ Q)
    (f g : M.Domain) :
    GhPointclass Z w R θ (fun x => ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b x ∧ Q a b) := by
  refine gh_pc_ex Z real ad dc th co (body := fun x a => ∃ b, M.mem b R ∧ GhCodePair w f g a b x ∧ Q a b) ?_
  refine gh_pc_ex Z real ad dc th co (body := fun x b => GhCodePair w f g (r x) b (l x) ∧ Q (r x) b) ?_
  have aa := gh_real_comp Z real co.2.1 co.1
  exact gh_pc_and Z real ad dc th (gh_pc_name_pair Z real ad dc th top aa co.2.1
    (gh_real_comp Z real co.1 co.1) f g) (pc aa co.2.1)

include real ad dc th co top in
theorem gh_pc_tagged_relation {Q : M.Domain → M.Domain → Prop} (pc : GhBinaryTest Z w R θ Q)
    (f g : M.Domain) {u v : M.Domain} (ur : M.mem u R) (vr : M.mem v R) :
    GhBinaryTest Z w R θ (fun x y => ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧
      GhCodePair w f g a u x ∧ GhCodePair w f g b v y ∧ Q a b) := by
  intro A B na nb
  let step x a b := GhCodePair w f g a u (A x) ∧ GhCodePair w f g b v (B x) ∧ Q a b
  refine gh_pc_ex Z real ad dc th co (body := fun x a => ∃ b, M.mem b R ∧ step x a b) ?_
  refine gh_pc_ex Z real ad dc th co (body := fun x b => step (l x) (r x) b) ?_
  have aa := gh_real_comp Z real co.2.1 co.1
  have ll := gh_real_comp Z real co.1 co.1
  exact gh_pc_and Z real ad dc th
    (gh_pc_name_tag Z real ad dc th co top aa (gh_real_comp Z real na ll) f g u ur)
    (gh_pc_and Z real ad dc th (gh_pc_name_tag Z real ad dc th co top co.2.1 (gh_real_comp Z real nb ll) f g v vr)
      (pc aa co.2.1))

#print axioms gh_pc_paired_image
#print axioms gh_pc_tagged_relation
#print axioms gh_pc_named_membership
end UltimateL.Intro.RankMarker
