import UltimateL_WoodinGHMartinUnion

/-! Downward containment holds at every word, and all incidences of a fixed proper initial segment eventually persist. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (slices : GhPrefixSlices (M := M) R κ W X U H f)

include Z in
theorem gh_prefix_read (same : ∀ Y, GhIndexUnion (M := M) R W j Y →
      GhWordSlice (M := M) R H f d Y) (sl : GhWordSlice (M := M) R H f d Y) :
    GhIndexUnion (M := M) R W j Y := by
  obtain ⟨B,law⟩ := gh_index_union Z R W j
  exact fun x => (sl x).trans (((same B law x).symm).trans (law x))

include Z ok union slices in
theorem gh_prefix_no_extra (dx : M.mem d X) (sl : GhWordSlice (M := M) R H f d Y) :
    M.MemberSubset Y A := by
  obtain ⟨j,jk,same⟩ := slices.1 d dx
  intro x xy
  obtain ⟨xr,i,ij,ix⟩ := (gh_prefix_read Z same sl x).mp xy
  exact (union x).mpr ⟨xr,i,ok.transitive j jk i ij,ix⟩

include Z ok slices in
theorem gh_prefix_retained (ik : M.mem i κ) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R H f d Y →
      ∀ x, M.mem x R → ∀ j, M.mem j i ∨ j = i → Rd_entry_d j x W → M.mem x Y := by
  obtain ⟨B,bu,ab⟩ := slices.2 i ik
  refine ⟨B,bu,?_⟩
  intro d db Y sl x xr j js jx
  obtain ⟨b,bk,ib,law⟩ := ab d db
  have jb := js.elim (fun ji => (ok.mem bk).transitive i ib j ji) (fun e => e.symm ▸ ib)
  exact (gh_prefix_read Z law sl x).mpr ⟨xr,j,jb,jx⟩

include Z ok slices in
theorem gh_prefix_nested (dx : M.mem d X) (ax : M.mem a X)
    (left : GhWordSlice (M := M) R H f d Y) (right : GhWordSlice (M := M) R H f a B) :
    M.MemberSubset Y B ∨ M.MemberSubset B Y := by
  obtain ⟨i,ik,h⟩ := slices.1 d dx
  obtain ⟨j,jk,g⟩ := slices.1 a ax
  have l := gh_prefix_read Z h left
  have r := gh_prefix_read Z g right
  have mono {i j Y B : M.Domain} (u : GhIndexUnion (M := M) R W i Y)
      (v : GhIndexUnion (M := M) R W j B) (le : M.MemberSubset i j) : M.MemberSubset Y B := by
    intro x xy
    obtain ⟨xr,k,ki,kx⟩ := (u x).mp xy
    exact (v x).mpr ⟨xr,k,le k ki,kx⟩
  rcases ok.compare_eq_l Z.1 ik jk with e|ij|ji
  · exact .inl (mono l r (fun _ a => e ▸ a))
  · exact .inl (mono l r ((ok.mem jk).transitive.memberSubset ij))
  exact .inr (mono r l ((ok.mem ik).transitive.memberSubset ji))

#print axioms gh_prefix_read
#print axioms gh_prefix_no_extra
#print axioms gh_prefix_retained
#print axioms gh_prefix_nested
end UltimateL.Intro.RankMarker
