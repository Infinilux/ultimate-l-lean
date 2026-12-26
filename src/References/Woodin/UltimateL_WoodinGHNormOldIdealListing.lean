import UltimateL_WoodinGHNormDenseCompare
import UltimateL_WoodinGHNormWadgeListing
import UltimateL_WoodinGHNormSelectedPassing

/-! The entire strict Wadge cut belonging to the *old* excluded level is
both a set and the range of a real-indexed graph in the *selected*
successor. This asserts no enumeration of the selected predecessor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 2600000

private set_predicate StrictDense / strictDense_m (w R f g d E Y) in M :=
  ⟪GhNormDenseRed(w,R,f,g,d,Y,E) ∧ ¬GhNormDenseRed(w,R,f,g,d,E,Y)⟫
private theorem strict_delta {n} (w R f g d E Y : Term n) : (strictDense_m w R f g d E Y).IsDelta0 :=
  .conj (gh_norm_dense_red_delta ..) (.neg (gh_norm_dense_red_delta ..))

theorem gh_norm_selected_old_ideal_listing {b : Basis M} {R x f g H B P S β U t E A S₀ U₀ β₀ ζ : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (old : GhSlidingMinimum Z b.w R b.T x f g E A S₀ U₀ β₀ ζ) :
    ∃ P' G, M.mem P' U ∧ M.mem G U ∧ (∀ Y, M.mem Y P' ↔ M.mem Y U₀ ∧ M.MemberSubset Y R) ∧
      M.IsSetFunctionFromTo J G R P' ∧ M.IsSetSurjectiveOnto J G R P' := by
  obtain ⟨eu,inc⟩ := gh_norm_selected_extends_old_reals Z bs dc idx xr sel old
  obtain ⟨er,_,_,ar,seed,lv,⟨su,_⟩,_,_,_,_,_,_,_,Q,a,W,rk,ez,hgt⟩ := old
  have sharp Y (yr : M.MemberSubset Y R) : M.mem Y U₀ ↔ WadgeStrict (D:=M) b.w R Y E := by
    have yp := (rk.1 Y).mpr yr
    obtain ⟨i,ia,ye⟩ := rk.2.2.1.2.1 Y yp
    have ⟨ep,za⟩ := rk.2.2.1.bound_l ez
    exact (hgt Y i ye).trans (rk.2.2.2.2 Y yp E ep i ia ζ za ye ez).symm
  have au₀ : M.mem A U₀ := by
    have tr₀ := ja_transitive_l S₀ P₀ seed.transitive lv.2
    obtain ⟨p,pr,tc⟩ := seed
    exact tr₀ S₀ su A (tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  obtain ⟨α,oa,succ⟩ := gh_norm_selected_stage_successor Z bs dc idx xr sel
  obtain ⟨V,v⟩ := ja_value_exists_l S P₀ α
  have st := ja_successor_l S P₀ oa succ v sel.genuine.level.2
  have tv := ja_transitive_l S P₀ sel.genuine.seed.transitive v
  obtain ⟨tr,rud,ru,_⟩ := gh_norm_selected_passing_in_stage Z bs dc idx xr sel
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z bs.reals rud ru
  obtain ⟨C,cu,cp⟩ := gh_norm_selected_native_powerset Z bs dc idx xr sel
  obtain ⟨d,dr,cmp⟩ := gh_norm_bounded_wadge_compare Z bs.reals idx
  have fr := (bs.reals.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (bs.reals.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ strictDense_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ strict_delta .. }
  let ρ : Env M 6 := ⟨fun i=>[b.w,R,f,g,d,E].get i,fun _=>R⟩
  obtain ⟨P',pu,filter⟩ := gh_norm_successor_separation Z tv st cu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases (tr R ru d dr) (Fin.cases eu.1 (fun i=>i.elim0)))))))
  have law Y : M.mem Y P' ↔ M.mem Y U₀ ∧ M.MemberSubset Y R := by
    have val : M.mem Y P' ↔ M.mem Y C ∧ StrictDense (M:=M) b.w R f g d E Y := by
      rw [filter];simp only [φ,schema_read,strictDense_sat_l Z Z.1];rfl
    have right : StrictDense (M:=M) b.w R f g d E Y ↔ WadgeStrict (D:=M) b.w R Y E :=
      and_congr (cmp Y E) (not_congr (cmp E Y))
    rw [val,cp,right]
    exact ⟨fun ⟨⟨_,yr⟩,below⟩=>⟨(sharp Y yr).mpr below,yr⟩,
      fun ⟨yo,yr⟩=>⟨⟨inc Y yr yo,yr⟩,(sharp Y yr).mp yo⟩⟩
  obtain ⟨G,gu,fn,onto⟩ := gh_norm_successor_wadge_listing Z bs.reals idx bs.finite tv st ru eu.1 er pu
    ⟨A,(law A).mpr ⟨au₀,ar⟩⟩ (fun Y yp=>by
      obtain ⟨yo,yr⟩ := (law Y).mp yp
      exact ⟨yr,(gh_signed_iff_either_reduces Z bs.reals bs.finite yr).mpr (.inl ((sharp Y yr).mp yo).1)⟩)
  exact ⟨P',G,pu,gu,law,fn,onto⟩

#print axioms gh_norm_selected_old_ideal_listing
end UltimateL.Intro.RankMarker
