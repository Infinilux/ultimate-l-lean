import UltimateL_WoodinGHDenseEval
import UltimateL_WoodinGHOrdinalNames
import UltimateL_WoodinGHMarkedMap
import UltimateL_WoodinGHContinuous

/-! A *bounded* single-real naming of signed continuous preimages of a
fixed target. Bad dense samples need not define a continuous map: they
still cannot name two real subsets. Completeness uses only genuine
continuous maps. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate GhNormSignedName / ghNormSignedName_m (w R f g d B k Y) in M :=
  ⟪∃ s ∈ R, ∃ c ∈ R, GhCodePair(w,f,g,s,c,k) ∧
    ∀ x ∈ R, x ∈ Y ↔ (s = f ↔ ∃ y ∈ B, GhDenseEval(w,R,f,g,d,c,x,y))⟫

theorem gh_norm_signed_name_delta {n} (w R f g d B k Y : Term n) :
    (ghNormSignedName_m w R f g d B k Y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_ordinal_pair_delta ..)
    (.forallMem _ (.iff (.mem ..) (.iff (.atom ..) (.existsMem _ (ghDenseEval_delta ..)))))))

theorem gh_norm_signed_name_unique {w R f g d B k Y X : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (yr : M.MemberSubset Y R) (xr : M.MemberSubset X R)
    (one : GhNormSignedName (M:=M) w R f g d B k Y) (two : GhNormSignedName (M:=M) w R f g d B k X) : Y=X := by
  obtain ⟨s,sr,c,cr,tag,read⟩ := one
  obtain ⟨s',sr',c',cr',tag',read'⟩ := two
  have raw y (h : M.mem y R) := fn0_of_function_l K ((real.2 y).mp h)
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw _ sr) (raw _ cr) (raw _ sr') (raw _ cr') tag tag'
  exact Z.1.eq_of_same_members _ _ fun x=> (Classical.em (M.mem x R)).elim
    (fun rr=>(read x rr).trans (read' x rr).symm) (fun no=>iff_of_false (fun h=>no (yr x h)) (fun h=>no (xr x h)))

theorem gh_norm_signed_names {w R f g I B : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I) (br : M.MemberSubset B R) :
    ∃ d, M.mem d R ∧ ∀ Y, M.MemberSubset Y R → GhSignedReducible Z R I Y B →
      ∃ k, M.mem k R ∧ GhNormSignedName (M:=M) w R f g d B k Y := by
  obtain ⟨d,dr,codes⟩ := gh_dense_codes Z real idx
  refine ⟨d,dr,?_⟩
  intro Y yr le
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have raw y (h : M.mem y R) := fn0_of_function_l K ((real.2 y).mp h)
  have assign (s F : M.Domain) (sr : M.mem s R) (mf : Map (M:=M) w R F)
      (law : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y F → (M.mem x Y ↔ (s=f ↔ M.mem y B))) :
      ∃ k, M.mem k R ∧ GhNormSignedName (M:=M) w R f g d B k Y := by
    obtain ⟨c,cr,read⟩ := codes F mf
    obtain ⟨k,tag⟩ := gh_codePair_exists Z real.1 idx (raw _ sr) (raw _ cr)
    refine ⟨k,(real.2 k).mpr (fn0_function_l K tag.1),s,sr,c,cr,tag,?_⟩
    intro x xr
    obtain ⟨y,yy,edge⟩ := mf.1.2.1 x xr
    have cy : M.mem y B ↔ ∃ v, M.mem v B ∧ GhDenseEval w R f g d c x v :=
      ⟨fun yb=>⟨y,yb,(read x y xr yy).mpr edge⟩,fun ⟨v,vb,ev⟩=>
        (fn0_function_l K mf.1).1.2 _ _ _ ((read x v xr (br v vb)).mp ev) edge ▸ vb⟩
    exact (law x xr y yy edge).trans (iff_congr ⟨fun h=>h ▸ fun _ => Iff.rfl,Z.1.eq_of_same_members _ _⟩ cy)
  rcases (gh_signed_iff_either_reduces Z real words yr).mp le with ⟨F,mf,yes⟩|⟨F,mf,no⟩
  · exact assign f F fr mf (fun x xr y yy xy => (yes x xr y yy xy).trans (by simp))
  · have ne : g≠f := (gh_index_distinct Z real.1 idx).symm
    exact assign g F gr mf (fun x xr y yy xy => (no x xr y yy xy).trans (by simp [ne]))

#print axioms gh_norm_signed_name_unique
#print axioms gh_norm_signed_names
end UltimateL.Intro.RankMarker
