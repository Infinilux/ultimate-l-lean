import ActualCommonTheta
import UltimateL_WoodinSteelClassification
import UltimateL_WoodinWadgeAD
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.RouteA
open UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z W in
theorem fixed_truth_shared (R x f g E : N.Domain) :
    GhFixedGoal (M:=N) x f g E R ↔ GhFixedGoal (M:=M) (e.map x) (e.map f) (e.map g) (e.map E) (e.map R) := by
  have eq : e.map ∘ (fun j : Fin 3 => [x,f,g].get j) =
      fun j : Fin 3 => [e.map x,e.map f,e.map g].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))
  unfold GhFixedGoal
  rw [←eq]
  exact rt_truth_image_l W.1 Z.1 e.map e.inj e.full (ghTraceReal decode decode_closed) E R (fun j=>[x,f,g].get j)

def IsFixedMinimum (w R x f g E : N.Domain) : Prop :=
  N.MemberSubset E R ∧ GhFixedGoal (M:=N) x f g E R ∧ ∀ B,N.MemberSubset B R →
    GhFixedGoal (M:=N) x f g B R → Reduces (M:=N) w R B E → Reduces (M:=N) w R E B

theorem min_fixed_shared {w R x f g E : N.Domain} (r : Baire_d I w R) (S : Baire_d J (e.map w) (e.map R)) :
    IsFixedMinimum (N:=N) w R x f g E ↔
      IsFixedMinimum (N:=M) (e.map w) (e.map R) (e.map x) (e.map f) (e.map g) (e.map E) := by
  let red (A B : N.Domain) := reduces_iff_same_reals Z W e (A:=A) (B:=B) r S
  constructor
  · rintro ⟨er,ok,min⟩
    refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr er,(fixed_truth_shared Z W e ..).mp ok,?_⟩
    intro B br good into
    obtain ⟨b,bs,rfl⟩ := range_of_reduces_to_represented Z W e r S br into
    exact (red E b).mp (min b bs ((fixed_truth_shared Z W e ..).mpr good) ((red b E).mpr into))
  · rintro ⟨er,ok,min⟩
    refine ⟨(image_subset_iff_l e.map e.inj e.full).mp er,(fixed_truth_shared Z W e ..).mpr ok,?_⟩
    intro b bs good into
    exact (red E b).mpr (min (e.map b) ((image_subset_iff_l e.map e.inj e.full).mpr bs)
      ((fixed_truth_shared Z W e ..).mp good) ((red b E).mp into))

/-- Every minimal external graph is an actual internal graph of the same minimum degree,
provided there is the internal selfdual minimum (proved by Package C for the marked
minimum). This is membership in N, not reflection of an arbitrary Delta²₁ definition. -/
theorem all_common_minima_are_internal {w R x f g E : N.Domain} (r : Baire_d I w R)
    (S : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (low : IsFixedMinimum (N:=N) w R x f g E)
    (sd : ∀ C,Cm_d R E C → Reduces (M:=N) w R E C)
    {Y : M.Domain} (other : IsFixedMinimum (N:=M) (e.map w) (e.map R) (e.map x) (e.map f) (e.map g) Y) :
    ∃ y, e.map y=Y ∧ IsFixedMinimum (N:=N) w R x f g y ∧
      Reduces (M:=N) w R E y ∧ Reduces (M:=N) w R y E := by
  obtainₛ C,neg := ⟪i ∈ R | i ∉ E⟫
  have ec := (reduces_iff_same_reals Z W e r S).mp (sd C neg)
  have imc : Cm_d (e.map R) (e.map E) (e.map C) := by
    intro z
    constructor
    · intro zc
      obtain ⟨t,tc,rfl⟩ := (e.full C z).mp zc
      exact ⟨e.mem.mpr ((neg t).mp tc).1,fun a=>((neg t).mp tc).2 (e.mem.mp a)⟩
    · rintro ⟨zr,ne⟩
      obtain ⟨t,tr,rfl⟩ := (e.full R z).mp zr
      exact e.mem.mpr ((neg t).mpr ⟨tr,fun a=>ne (e.mem.mpr a)⟩)
  have mapped := (min_fixed_shared Z W e r S).mp low
  have down : Reduces (M:=M) (e.map w) (e.map R) Y (e.map E) := by
    rcases unary_wadge_semilinearity_of_ad Z S ad _ _ _ mapped.1 other.1 imc with h|h
    · exact h
    · exact other.2.2 _ mapped.1 mapped.2.1 (reduces_trans Z S ec h)
  obtain ⟨y,_,rfl⟩ := range_of_reduces_to_represented Z W e r S other.1 down
  have re := (reduces_iff_same_reals Z W e r S).mpr down
  have internal := (min_fixed_shared Z W e r S).mpr other
  exact ⟨y,rfl,internal,low.2.2 y internal.1 internal.2.1 re,re⟩

#print axioms fixed_truth_shared
#print axioms min_fixed_shared
#print axioms all_common_minima_are_internal
end UltimateL.RouteOrdGame
