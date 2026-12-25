import UltimateL_WoodinGHSlidingValues
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}
variable {o v : M.Domain}


variable {p' r' n' Y' : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (ow : M.mem o w) (ew : M.mem e w)
    (zo : z ≠ o) (ze : z ≠ e) (oe : o ≠ e)
    (rr : M.mem r R) (rs : M.mem r' R)
    (pow : GhSlidingPower (M:=M) R U P)


set_predicate GhWideDefault / ghWideDefault_m (V X x B y) in M :=
  ⟪y ∈ X ∧ (rd_entry0_sat_l(B,y,V) ∨
    ((y ⊆ x ∧ x ⊆ y) ∧ ∀ d ∈ X, ¬ rd_entry0_sat_l(B,d,V)))⟫

theorem gh_wide_default_delta {n} (V X x B y : Term n) :
    (ghWideDefault_m V X x B y).IsDelta0 :=
  .conj (.mem _ _) <| .disj (rd_entry0_delta_l ..) <| .conj
    (.conj (.atom _ _ _) (.atom _ _ _)) (.forallMem _ (.neg (rd_entry0_delta_l ..)))

include Z in
set_option maxHeartbeats 1300000 in
/-- Add a genuine default value at every ill-formed name and trim
the resulting graph to P × X without any collection in U. -/
theorem gh_wide_total
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (pu : M.mem P U) (xu : M.mem X U) (xx : M.mem x X) (vu : M.mem V U)
    (single : ∀ B y y', Rd_entry_d B y V → Rd_entry_d B y' V → y=y')
    (onto : ∀ y, M.mem y X → ∃ B, M.mem B P ∧ Rd_entry_d B y V) :
    ∃ G, M.mem G U ∧ M.IsSetFunctionFromTo J G P X ∧ M.IsSetSurjectiveOnto J G P X := by
  have tu := ja_transitive_l S P₀ tr lev.2
  have xu' := tu X xu x xx
  have unique B y y' (byx : GhWideDefault V X x B y) (byx' : GhWideDefault V X x B y') : y=y' := by
    rcases byx with ⟨yx,hy|⟨eq,none⟩⟩
    · rcases byx' with ⟨_,hy'|⟨_,none⟩⟩
      · exact single _ _ _ hy hy'
      exact (none y yx hy).elim
    rcases byx' with ⟨yx',hy'|⟨eq',_⟩⟩
    · exact (none y' yx' hy').elim
    exact Z.1.eq_of_same_members y y' fun a =>
      ⟨fun ay => eq'.2 a (eq.1 a ay),fun ay => eq.2 a (eq'.1 a ay)⟩
  obtainₛ (point) G,gf,read := ⟪B ∈ P ↦ y ∈ X | GhWideDefault(V,X,x,B,y)⟫ using J
  case bound =>
    exact fun _ _ _ h => h.1
  case total =>
    intro B _
    by_cases ex : ∃ y, M.mem y X ∧ Rd_entry_d B y V
    · obtain ⟨y,yx,by'⟩ := ex
      have hit : GhWideDefault V X x B y := ⟨yx,.inl by'⟩
      exact ⟨y,hit⟩
    have hit : GhWideDefault V X x B x :=
      ⟨xx,.inr ⟨⟨fun _ => id,fun _ => id⟩,fun y yx by' => ex ⟨y,yx,by'⟩⟩⟩
    exact ⟨x,hit⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghWideDefault_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ gh_wide_default_delta .. }
  let ρ : Env M 3 := ⟨fun i => [V,X,x].get i,fun _ => V⟩
  obtain ⟨W,wu,row⟩ := gh_sliding_relation Z lim tr lev φ ρ pu xu
    (Fin.cases vu (Fin.cases xu (Fin.cases xu' (fun i => i.elim0))))
  have law B y : Rd_entry_d B y W ↔ M.mem B P ∧ M.mem y X ∧ GhWideDefault V X x B y := by
    rw [row]
    simp only [φ,schema_eval,ghWideDefault_sat_l Z.1]
    rfl
  have gu := gh_sliding_trim Z lim tr lev pu xu wu gf (fun y yx B _ =>
    (law B y).trans ((and_congr_right fun _ => and_iff_right yx).trans (read B y).symm))
  refine ⟨G,gu,gf,?_⟩
  intro y yx
  obtain ⟨B,bp,by'⟩ := onto y yx
  exact ⟨B,bp,(read B y).mpr ⟨bp,yx,.inl by'⟩⟩

#print axioms gh_wide_total
end UltimateL.Intro.RankMarker
