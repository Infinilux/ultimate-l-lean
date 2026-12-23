import UltimateL_WoodinGHStrict
import UltimateL_Intro_WadgeCover

/-! In the actual relative model L(A,R), the hypothesis V=L(P(R)) of
Steel–Trang Theorem 1 uses the powerset calculated in **that** model.
Code L(B) using the Jensen hierarchy on tc({B}), i.e. Seed B B. No
external powerset agreement, determinacy, or reflection is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)

include Z in
/-- An inner Jensen class over a transitive seed T that contains *both*
generator parameters A,R contains every object in L(A,R); no shared
second parameter between its seed and the source seed is required. -/
theorem gh_steel_trang_seed_inclusion {A R S T : M.Domain}
    (s : Seed (M:=M) A R S) (tr : M.TransitiveSet T)
    (aT : La_d T A) (rT : La_d T R) :
    ∀ y, La_d S y → La_d T y := by
  let N := relativeModel Z T
  let W := la_model_zf_l T Z tr
  let j := la_inner_l Z tr
  let a : N.Domain := ⟨A,aT⟩
  let r : N.Domain := ⟨R,rT⟩
  obtain ⟨U,hu⟩ := seed_exists W a r
  have eq : S = U.val := s.unique Z (hu.image Z W j)
  obtain ⟨f,_,comm⟩ := nested_jensen Z W j s.transitive U (fun _ => by rw [eq])
  intro y hy
  let z : (relativeModel Z S).Domain := ⟨y,hy⟩
  exact (show (f z).val = y from comm z) ▸ (f z).property

include Z in
/-- Use an untagged single generator P=P(R), rather than assuming the
new Jensen seed separately names R. Both original parameters are
elements of the internal P, including R itself. -/
theorem gh_steel_trang_inner_powerset_exhausts {A R S P T : M.Domain}
    (s : Seed (M:=M) A R S) (capt : ∀ y, La_d S y) (ar : M.MemberSubset A R)
    (power : M.IsPowerSetOf P R) (t : Seed (M:=M) P P T) : ∀ y, La_d T y := by
  have inP {y} (yp : M.mem y P) : La_d T y :=
    la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z) yp
  exact fun y => gh_steel_trang_seed_inclusion Z s t.transitive
    (inP ((power A).mpr ar)) (inP ((power R).mpr (fun _ h => h))) y (capt y)

/-- Every original UB-generated relative universe has the exact
inner-powerset Jensen description. Stronger than existence: this is
true for any native powerset representative and its singleton seed. -/
theorem gh_steel_trang_relative_inner_powerset :
    GhForRelative fun {L} _ R => ∀ P, L.IsPowerSetOf P R →
      ∀ T, Seed (M:=L) P P T → ∀ y, La_d T y := by
  intro V C _ _ _ _ A S _ ar _ t D
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists B a U
  have all : ∀ y : L.Domain, La_d s y := by
    have eq : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eq
    rw [id]
    exact la_model_all_l D t.transitive
  intro P power T seed
  exact gh_steel_trang_inner_powerset_exhausts B hs all (fun y hy => ar y.val hy) power seed

#print axioms gh_steel_trang_seed_inclusion
#print axioms gh_steel_trang_inner_powerset_exhausts
#print axioms gh_steel_trang_relative_inner_powerset
end UltimateL.Intro.RankMarker
