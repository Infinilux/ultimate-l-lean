import UltimateL_WoodinGHNormFinal

/-! A single positive tree for the family suffices as soon as there
is one successful section. No rank comparison or scale is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {w R I x f g E A S U β ζ θ D r F κ : M.Domain}

set_predicate GhEscapeSection / ghEscapeSection_m (w f g r D t) in M :=
  ⟪∃ c ∈ D, GhCodePair(w,f,g,r,t,c)⟫

private theorem section_delta {n} (w f g r D t : Term n) :
    (ghEscapeSection_m w f g r D t).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))

/- In the original carrier, a successful real section already forces
the entire family out. The section need not be the original minimum. -/
set_option maxHeartbeats 1300000 in
theorem gh_passing_family_outside
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (rr : M.mem r R) (row : GhNormFamilyRow (M:=M) w R f g D r F)
    (hit : GhFixedGoal (M:=M) x f g F R) : ¬ M.mem D U := by
  intro du
  obtain ⟨er,_,least,_,seed,lev,⟨su,ready⟩,_,_,_,out,_⟩ := cut
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have rs : M.mem R S := by
    obtain ⟨p,pa,ts,ps,_⟩ := seed
    exact ts p ps R ((pa R).mpr (.inr rfl))
  have ru := tr S su R rs
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghEscapeSection_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ section_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,f,g,r,D].get i,fun _ => w⟩
  obtain ⟨B,bu,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev ru φ ρ
    (Fin.cases wu (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr) (Fin.cases (tr R ru r rr)
      (Fin.cases du (fun i => i.elim0))))))
  have eq : B = F := by
    apply Z.1.eq_of_same_members
    intro t
    have bit : M.mem t B ↔ M.mem t R ∧ GhEscapeSection (M:=M) w f g r D t := by
      rw [law]
      simp only [φ,schema_read,ghEscapeSection_sat_l Z.1]
      rfl
    exact bit.trans ⟨fun ⟨h,q⟩ => (row.2 t h).mpr q,
      fun y => ⟨row.1 t y,(row.2 t (row.1 t y)).mp y⟩⟩
  have fu : M.mem F U := eq ▸ bu
  exact out (gh_ready_under_signed_map Z real words seed tr su ready fu er (least F row.1 hit))

/-- A coinitial family necessarily has a successful row. -/
theorem gh_coinitial_family_outside
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) : ¬ M.mem D U := by
  obtain ⟨_,_,rr,row,yes,_⟩ := cover E cut.1 cut.2.1
  exact gh_passing_family_outside Z real idx words cut rr row yes

/-- One side at D gives both sides at the original E. -/
theorem gh_original_scs_of_family_tree
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (th : Theta J R θ) (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (dr : M.MemberSubset D R) (cover : GhNormFamilyCoinitial Z w R I x f g D)
    (ord : M.IsOrdinal κ) (tree : GhOrdinaryProjection Z w κ D) :
    GhTwoSuslin Z w R E := by
  have miss := gh_coinitial_family_outside Z real idx words cut cover
  obtain ⟨er,_,_,_,_,_,_,_,_,_,out,sharp,_⟩ := cut
  exact (gh_sliding_single_tree Z real th er out sharp).mpr ⟨D,κ,dr,miss,ord,tree⟩

theorem gh_hard_family_tree_absurd
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (canon : GhNormCanonical Z w R I x f g D)
    (ord : M.IsOrdinal κ) (tree : GhOrdinaryProjection Z w κ D) : False :=
  gh_coinitial_family_outside Z real idx words hard.1 canon.2.2.2
    (hard.2.2.1 D κ canon.1 ord tree)

/-- The same theta-zero hard inputs as the packed construction.
This endpoint stops at the family, without forming any comparison. -/
theorem gh_hard_canonical_family_obstruction {B Y : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (ad : AD_d J) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (mn : GhDegreeMinimum Z R I)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ D, GhNormCanonical Z w R I x f g D ∧ ¬ M.mem D U ∧
      ¬ ∃ κ, M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ D := by
  obtain ⟨b,_,_,_,chart⟩ := gh_norm_arithmetic_diagram_exists Z real idx
  have ew := chart.omega
  subst w
  have ei : b.T=I := Z.1.eq_of_same_members _ _ (fun s=>(chart.basis.finite s).trans (words s).symm)
  subst I
  obtain ⟨D,canon⟩ := gh_norm_final_hard_canonical Z chart.basis dc idx ad xr th zero hard mn br source gen
  refine ⟨D,canon,gh_coinitial_family_outside Z real idx words hard.1 canon.2.2.2,?_⟩
  rintro ⟨κ,ord,tree⟩
  exact gh_hard_family_tree_absurd Z real idx words hard canon ord tree

#print axioms gh_passing_family_outside
#print axioms gh_coinitial_family_outside
#print axioms gh_original_scs_of_family_tree
#print axioms gh_hard_family_tree_absurd
#print axioms gh_hard_canonical_family_obstruction
end UltimateL.Intro.RankMarker
