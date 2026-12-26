import UltimateL_WoodinGHNamedRudTests
import UltimateL_WoodinGHTotalAdjunctionLift
/-! One actual presented preparation: the input chart and all binary
fibers, indexed by all pairs of its represented objects. All old labels
can be translated to the new chart by a single fixed real tag. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T F E P : M.Domain} (real : Baire_d J w R)
 (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

def ghFour {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem gh_four_names {w : M.Domain} {a b c d : M.Domain → M.Domain}
 (an : GhRealName (M:=M) w a) (bn : GhRealName (M:=M) w b)
 (cn : GhRealName (M:=M) w c) (dn : GhRealName (M:=M) w d) :
 GhVariables (M:=M) w (fun x => ghFour (a x) (b x) (c x) (d x)) := by
  intro i
  refine Fin.cases an (fun j => ?_) i
  refine Fin.cases bn (fun k => ?_) j
  exact Fin.cases cn (fun _ => dn) k

include real ad dc th idx in
set_option maxHeartbeats 1200000 in
theorem gh_native_all_fibers
 (pres : GhPresented Z w R θ E) (wf : Wc_map_d R P T F)
 (rd : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
 (edge : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem z y))
 (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F) :
 ∃ U X Q H, GhPresented Z w R θ X ∧ Wc_map_d R Q U H ∧
   (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c X) ∧
   (∀ a b z y, Rd_entry_d a z H → Rd_entry_d b y H → (Rd_entry_d a b Q ↔ M.mem z y)) ∧
   (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x H) ∧
   (∀ z, M.mem z U ↔ M.mem z T ∨ ∃ x y, M.mem x T ∧ M.mem y T ∧ Rd_fiber_d x y z) ∧
   ∃ h, M.mem h R ∧ ∀ p a z, M.mem p R → GhCodePair w f g p h a → Rd_entry_d p z F → Rd_entry_d a z H := by
  classical
  let D a := if h : M.mem a R then (wf.function.2.1 a h).choose else T
  have rdD a (ar : M.mem a R) : Rd_entry_d a (D a) F := by
    simpa [D,ar] using (wf.function.2.1 a ar).choose_spec.2
  have dt a (ar : M.mem a R) := (wf.function.bound_l (rdD a ar)).2
  have onto x (xt : M.mem x T) : ∃ p, M.mem p R ∧ D p=x := by
    obtain ⟨p,pr,px⟩ := wf.onto x xt
    exact ⟨p,pr,(fn0_function_l K wf.function).1.2 _ _ _ (rdD p pr) px⟩
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have coord a (ar : M.mem a R) : M.mem (l a) R ∧ M.mem (r a) R := by
    have af := fn0_of_function_l K ((real.2 a).mp ar)
    exact ⟨(real.2 _).mpr (fn0_function_l K (co.1.2.2 a af)),(real.2 _).mpr (fn0_function_l K (co.2.1.2.2 a af))⟩
  let u k := (rd_fiber_exists_l K (D (l k)) (D (r k))).choose
  have us k : Rd_fiber_d (D (l k)) (D (r k)) (u k) := (rd_fiber_exists_l K _ _).choose_spec
  let rule k b := Rd_entry_d (D b) (D (r k)) (D (l k))
  have er : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have pc : GhBinaryTest Z w R θ rule := by
    intro a b an bn
    have la := gh_real_comp Z real co.1 an
    have ra := gh_real_comp Z real co.2.1 an
    exact gh_four_named_rud_test Z real ad dc th wf edge @er D rdD .fiber _
      (gh_four_names la ra la bn)
  have below k (kr : M.mem k R) : M.MemberSubset (u k) T :=
    fun t tu => (rd_entry_transitive_l wf.transitive (dt _ (coord k kr).1) ((us k t).mp tu)).1
  have read k b y (_ : M.mem k R) (by' : Rd_entry_d b y F) : rule k b ↔ M.mem y (u k) := by
    have br := (wf.function.bound_l by').1
    obtain rfl := (fn0_function_l K wf.function).1.2 _ _ _ by' (rdD _ br)
    exact (us k _).symm
  obtain ⟨U,X,Q,H,xp,un,wc,rd',ed',keep,lift⟩ := gh_adjoin_subset_family_lift Z real ad dc th idx wf edge below read @er @pc
  refine ⟨U,X,Q,H,xp,wc,rd',ed',fun x a xr xa => keep x a x xr xa (mark x a xr xa),?_,lift⟩
  intro z
  refine (un z).trans (or_congr_right ⟨?_,?_⟩)
  · rintro ⟨k,kr,rfl⟩; exact ⟨_,_,dt _ (coord k kr).1,dt _ (coord k kr).2,us k⟩
  · rintro ⟨x,y,xt,yt,fi⟩
    obtain ⟨a,ar,ax⟩ := onto x xt
    obtain ⟨b,br,by'⟩ := onto y yt
    obtain ⟨k,kf,lk,rk⟩ := co.2.2 a b (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 b).mp br))
    have uk := us k
    rw [lk,rk,ax,by'] at uk
    exact ⟨k,(real.2 _).mpr (fn0_function_l K kf),Z.1.eq_of_same_members _ _ (fun v => (fi v).trans (uk v).symm)⟩
#print axioms gh_native_all_fibers
end UltimateL.Intro.RankMarker
