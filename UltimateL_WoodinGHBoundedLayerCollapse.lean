import UltimateL_WoodinGHSlidingWindow
import UltimateL_WoodinGHSlidingCardinal
import UltimateL_WoodinGHLocalFiniteHull
import UltimateL_WoodinGHLocalChartExtend
import UltimateL_WoodinGHLocalSeedBase

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

set_predicate GhLocalOrdinalLift / ghLocalOrdinalLift_m (H F a d x y) in M :=
  ⟪∃ z ∈ H, rd_entry0_sat_l(x,z,F) ∧ ((z ∈ a ∧ y = z) ∨ (¬ z ∈ a ∧ y = d))⟫

theorem gh_local_ordinal_lift_delta {n} (H F a d x y : Term n) :
    (ghLocalOrdinalLift_m H F a d x y).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.atom ..))))

set_predicate GhLocalOrdinalComparison / ghLocalOrdinalComparison_m (H F a d x y) in M :=
  ⟪∃ u ∈ H, ∃ v ∈ H, GhLocalOrdinalLift(H,F,a,d,x,u) ∧
    GhLocalOrdinalLift(H,F,a,d,y,v) ∧ u ∈ v⟫

theorem gh_local_ordinal_comparison_delta {n} (H F a d x y : Term n) :
    (ghLocalOrdinalComparison_m H F a d x y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_local_ordinal_lift_delta ..)
    (.conj (gh_local_ordinal_lift_delta ..) (.mem ..))))

include Z in
set_option maxHeartbeats 2100000 in
/-- An ordinal of a transitive collapse is a U-length as soon as the
ordinal is nonempty. Only H and its real chart F are required in U.
The Mostowski map and the actual rank graph are ambient. -/
theorem gh_sliding_collapse_length
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (ru : M.mem R U) (hu : M.mem H U) (fu : M.mem F U)
    (fn : M.IsSetFunctionFromTo J F R H) (onto : M.IsSetSurjectiveOnto J F R H)
    (tt : M.TransitiveSet T) (iso : Mc_iso_d H T L)
    (ot : M.mem η T) (ord : M.IsOrdinal η) (pos : ∃ j, M.mem j η) :
    GhSlideLength Z R U η := by
  obtain ⟨e,ee⟩ := pos
  obtain ⟨a,ae⟩ := iso.onto η ot
  obtain ⟨d,de⟩ := iso.onto e (tt η ot e ee)
  have ah := (iso.function.bound_l ae).1
  have dh := (iso.function.bound_l de).1
  have da := (iso.member _ _ _ _ de ae).mpr ee
  have tu := ja_transitive_l S P₀ tr lev.2
  have unique x u v (xu : GhLocalOrdinalLift (M:=M) H F a d x u)
      (xv : GhLocalOrdinalLift (M:=M) H F a d x v) : u = v := by
    obtain ⟨z,_,xz,hz⟩ := xu
    obtain ⟨t,_,xt,ht⟩ := xv
    obtain rfl := fn.1.2 x _ _ xz xt
    rcases hz with ⟨za,uz⟩|⟨nz,ud⟩ <;> rcases ht with ⟨za',vz⟩|⟨nz',vd⟩
    · exact Z.1.eq_of_same_members u v (fun i => (uz i).trans (vz i).symm)
    · exact (nz' za).elim
    · exact (nz za').elim
    · exact Z.1.eq_of_same_members u v (fun i => (ud i).trans (vd i).symm)
  have total x (xr : M.mem x R) :
      ∃ u, M.mem u H ∧ M.mem u a ∧ GhLocalOrdinalLift (M:=M) H F a d x u := by
    obtain ⟨z,zh,xz⟩ := fn.2.2 x xr
    by_cases za : M.mem z a
    · exact ⟨z,zh,za,z,zh,xz,.inl ⟨za,fun _ => Iff.rfl⟩⟩
    · exact ⟨d,dh,da,z,zh,xz,.inr ⟨za,fun _ => Iff.rfl⟩⟩
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ ghLocalOrdinalComparison_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ gh_local_ordinal_comparison_delta .. }
  let ρ : Env M 4 := ⟨fun i => [H,F,a,d].get i,fun _ => H⟩
  obtain ⟨W,wu,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ ru ru
    (Fin.cases hu (Fin.cases fu (Fin.cases (tu H hu a ah) (Fin.cases (tu H hu d dh) (fun i => i.elim0)))))
  have law x y (xr : M.mem x R) (yr : M.mem y R) :
      Rd_entry_d x y W ↔ GhLocalOrdinalComparison H F a d x y := by
    rw [cut,and_iff_right xr,and_iff_right yr]
    simp only [φ,schema_eval,ghLocalOrdinalComparison_sat_l Z.1]
    rfl
  obtainₛ (point) G,gf,value := ⟪x ∈ R ↦ i ∈ η |
    ∃ u ∈ H, GhLocalOrdinalLift(H,F,a,d,x,u) ∧ rd_entry0_sat_l(u,i,L)⟫ using J
  case value =>
    intro x xr
    obtain ⟨u,uh,ua,xu⟩ := total x xr
    obtain ⟨i,_,ui⟩ := (iso.bijection_l K).1.1.2.2 u uh
    refine ⟨i,(iso.member _ _ _ _ ui ae).mp ua,⟨u,uh,xu,ui⟩,?_⟩
    rintro j ⟨v,_,xv,vj⟩
    obtain rfl := unique _ _ _ xu xv
    exact (iso.bijection_l K).1.1.1.2 _ _ _ ui vj
  refine ⟨ord,G,W,gf,?_,wu,?_⟩
  · intro i ie
    obtain ⟨u,ui⟩ := iso.onto i (tt η ot i ie)
    have uh := (iso.function.bound_l ui).1
    obtain ⟨x,xr,xu⟩ := onto u uh
    exact ⟨x,xr,(value x i).mpr ⟨xr,u,uh,⟨u,uh,xu,.inl ⟨(iso.member _ _ _ _ ui ae).mpr ie,fun _ => Iff.rfl⟩⟩,ui⟩⟩
  intro x y xr yr
  refine (law x y xr yr).trans ⟨?_,?_⟩
  · rintro ⟨u,uh,v,vh,xu,yv,uv⟩
    obtain ⟨i,ie,xi⟩ := gf.2.2 x xr
    obtain ⟨j,je,yj⟩ := gf.2.2 y yr
    obtain ⟨_,u',_,xu',ui⟩ := (value x i).mp xi
    obtain ⟨_,v',_,yv',vj⟩ := (value y j).mp yj
    obtain rfl := unique _ _ _ xu xu'
    obtain rfl := unique _ _ _ yv yv'
    exact ⟨i,ie,xi,j,je,yj,(iso.member _ _ _ _ ui vj).mp uv⟩
  rintro ⟨i,_,xi,j,_,yj,ij⟩
  obtain ⟨_,u,uh,xu,ui⟩ := (value x i).mp xi
  obtain ⟨_,v,vh,yv,vj⟩ := (value y j).mp yj
  exact ⟨u,uh,v,vh,xu,yv,(iso.member _ _ _ _ ui vj).mpr ij⟩

#print axioms gh_sliding_collapse_length
end UltimateL.Intro.RankMarker
