import UltimateL_WoodinGHVoteRootCoherence
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z
/-- A predecessor outside C may be allowed, provided it is an exact
duplicate of a named predecessor inside C. This avoids requiring a
chosen collapse to be extensional. -/
def GhProtectedRepresentatives (R P C : M.Domain) : Prop :=
  ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P →
    ∃ c, M.mem c C ∧ Rd_entry_d c b P ∧ GhPredEq (M := M) R P a c

theorem gh_pred_eq_collapse_value {R P T F a b x y : M.Domain}
    (wf : Wc_map_d R P T F) (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F)
    (same : GhPredEq (M := M) R P a b) : x = y := by
  have ⟨ar,xt⟩ := wf.function.bound_l ax
  have ⟨br,yt⟩ := wf.function.bound_l by'
  apply Z.1.eq_of_same_members
  intro u
  constructor
  · intro ux
    have ut := wf.transitive x xt u ux
    obtain ⟨c,cr,ca,cu⟩ := (wf.equation a ar x xt ax u ut).mp ux
    exact (wf.equation b br y yt by' u ut).mpr ⟨c,cr,(same c cr).mp ca,cu⟩
  · intro uy
    have ut := wf.transitive y yt u uy
    obtain ⟨c,cr,cb,cu⟩ := (wf.equation b br y yt by' u ut).mp uy
    exact (wf.equation a ar x xt ax u ut).mpr ⟨c,cr,(same c cr).mpr cb,cu⟩

theorem gh_collapse_on_protected_representatives {R P Q T V F H C : M.Domain}
    (source : Wc_map_d R P T F) (slice : Wc_map_d R Q V H)
    (sub : M.MemberSubset C R)
    (same : ∀ a b, M.mem a C → M.mem b C → (Rd_entry_d a b P ↔ Rd_entry_d a b Q))
    (sourceClosed : GhProtectedRepresentatives (M := M) R P C)
    (sliceClosed : GhProtectedRepresentatives (M := M) R Q C)
    (a x y : M.Domain) (ac : M.mem a C) (ax : Rd_entry_d a x F) (ay : Rd_entry_d a y H) : x = y := by
  obtainₛ B,read := ⟪b ∈ C | ∃ s ∈ T, ∃ t ∈ V,
    rd_entry0_sat_l(b,s,F) ∧ rd_entry0_sat_l(b,t,H) ∧ s ≠ t⟫
  apply Classical.byContradiction
  intro h
  have ab := (read a).mpr ⟨ac,x,(source.function.bound_l ax).2,y,(slice.function.bound_l ay).2,ax,ay,h⟩
  have bc : M.MemberSubset B R := fun b bb => sub b ((read b).mp bb).1
  obtain ⟨b,bb,least⟩ := slice.well_founded_l (ZF.modelsKP Z) B bc ⟨a,ab⟩
  obtain ⟨bc',p,pt,q,qv,bp,bq,neq⟩ := (read b).mp bb
  apply neq
  have agree c r s (cr : M.mem c C) (cq : Rd_entry_d c b Q)
      (cf : Rd_entry_d c r F) (ch : Rd_entry_d c s H) : r = s := by
    apply Classical.byContradiction
    intro wrong
    exact least c ((read c).mpr ⟨cr,r,(source.function.bound_l cf).2,
      s,(slice.function.bound_l ch).2,cf,ch,wrong⟩) cq
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro zp
    have zt := source.transitive p pt z zp
    obtain ⟨c,cr,cp,cz⟩ := (source.equation b (sub b bc') p pt bp z zt).mp zp
    obtain ⟨c',cc,cp',eq'⟩ := sourceClosed c b cr bc' cp
    have cq := (same c' b cc bc').mp cp'
    obtain ⟨r,_,cf⟩ := source.function.2.1 c' (sub c' cc)
    obtain ⟨y,yv,cy⟩ := slice.function.2.1 c' (sub c' cc)
    have eq := (gh_pred_eq_collapse_value Z source cz cf eq').trans (agree c' r y cc cq cf cy)
    exact eq.symm ▸ (slice.equation b (sub b bc') q qv bq y yv).mpr ⟨c',sub c' cc,cq,cy⟩
  · intro zq
    have zv := slice.transitive q qv z zq
    obtain ⟨c,cr,cq,cz⟩ := (slice.equation b (sub b bc') q qv bq z zv).mp zq
    obtain ⟨c',cc,cq',eq'⟩ := sliceClosed c b cr bc' cq
    have cp := (same c' b cc bc').mpr cq'
    obtain ⟨r,_,ch⟩ := slice.function.2.1 c' (sub c' cc)
    obtain ⟨y,yt,cy⟩ := source.function.2.1 c' (sub c' cc)
    have eq := (agree c' y r cc cq' cy ch).trans (gh_pred_eq_collapse_value Z slice cz ch eq').symm
    exact eq ▸ (source.equation b (sub b bc') p pt bp y yt).mpr ⟨c',sub c' cc,cp,cy⟩

/-- An induced subgraph alone does not control collapse values. If both
graphs have no additional predecessors of the protected names, then
their genuine weak-collapse values agree on those names. Neither graph
needs to be extensional, and the collapse carriers may differ. -/
theorem gh_collapse_on_predclosed_names {R P Q T V F H C : M.Domain}
    (source : Wc_map_d R P T F) (slice : Wc_map_d R Q V H)
    (sub : M.MemberSubset C R)
    (same : ∀ a b, M.mem a C → M.mem b C → (Rd_entry_d a b P ↔ Rd_entry_d a b Q))
    (sourceClosed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P → M.mem a C)
    (sliceClosed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b Q → M.mem a C)
    (a x y : M.Domain) (ac : M.mem a C) (ax : Rd_entry_d a x F) (ay : Rd_entry_d a y H) : x = y :=
  gh_collapse_on_protected_representatives Z source slice sub same
    (fun u v ur vc uv => ⟨u,sourceClosed u v ur vc uv,uv,fun _ _ => Iff.rfl⟩)
    (fun u v ur vc uv => ⟨u,sliceClosed u v ur vc uv,uv,fun _ _ => Iff.rfl⟩)
    a x y ac ax ay

/-- Protected canonical anchors transfer literally; neither finite
diagram agreement nor merely being a subgraph is used as closure. -/
theorem gh_anchor_on_predclosed_names {w R f g P Q T V F H C : M.Domain}
    (source : Wc_map_d R P T F) (slice : Wc_map_d R Q V H)
    (sub : M.MemberSubset C R)
    (same : ∀ a b, M.mem a C → M.mem b C → (Rd_entry_d a b P ↔ Rd_entry_d a b Q))
    (sourceClosed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P → M.mem a C)
    (sliceClosed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b Q → M.mem a C)
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    {x a : M.Domain} (xr : M.mem x R) (ac : M.mem a C) (xa : GhCodePair w f g x f a) :
    Rd_entry_d a x H := by
  obtain ⟨y,_,ay⟩ := slice.function.2.1 a (sub a ac)
  exact (gh_collapse_on_predclosed_names Z source slice sub same sourceClosed sliceClosed
    a x y ac (anchors x a xr xa) ay).symm ▸ ay

#print axioms gh_collapse_on_protected_representatives
#print axioms gh_collapse_on_predclosed_names
#print axioms gh_anchor_on_predclosed_names
end UltimateL.Intro.RankMarker
