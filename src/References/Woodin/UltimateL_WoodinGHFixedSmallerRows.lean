import UltimateL_WoodinGHSignedExitUnion
import UltimateL_WoodinGHSeedCone
import UltimateL_WoodinGHReadyPairRank
import UltimateL_WoodinGHSteelTrangOldThreshold
import UltimateL_WoodinGHClubProductIndex
import UltimateL_WoodinGHNativeJensenReadyAboveOmega

/-!
All smaller real rows in an actual ready stage.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β η Y₁ W₀ I f g z : M.Domain}
variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "l" => kp_pair_l k
variable {v r p j h u : N.Domain} (real : Baire_d J (e.map v) (e.map r)) (low : Baire_d l v r)
    (ad : AD_d J) (ar : M.MemberSubset A (e.map r)) (out : ∀ D, e.map D ≠ A)
    (seed : Seed (M:=M) A (e.map r) S) (tu : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su)

include real low ad ar out seed tu ready in
theorem gh_fixed_smaller_real_set (pr : N.MemberSubset p r) : M.mem (e.map p) U := by
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 (e.map v)
  have no : ¬ GhSignedReducible Z (e.map r) I A (e.map p) := by
    intro h
    have avoid (d : N.Domain) (t : Reduces (M:=M) (e.map v) (e.map r) A (e.map d)) : False := by
      obtain ⟨a,_,eq⟩ := range_of_reduces_to_represented Z W e low real ar t
      exact out a eq
    rcases (gh_signed_iff_either_reduces Z real finite ar).mp h with ok | flip
    · exact avoid p ok
    obtainₛ d,cut := ⟪x ∈ r | x ∉ p⟫ via₀ (ZF.modelsKP W)
    apply avoid d
    refine reduces_of_flip_compl flip ?_
    intro y yr
    obtain ⟨b,br,rfl⟩ := (e.full r y).mp yr
    exact e.mem.trans ((cut b).trans ((and_iff_right br).trans (not_congr e.mem.symm)))
  have up := (image_subset_iff_l e.map e.inj e.full).mpr pr
  have lt := gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) up ar no
  have au : M.mem A U := by
    obtain ⟨p',pair,_,pt,_⟩ := seed
    exact tu p' (tu S su p' pt) A ((pair A).mpr (.inl rfl))
  exact gh_ready_under_signed_map Z real finite seed tu su ready au up
    ((gh_signed_iff_either_reduces Z real finite up).mpr (.inl lt.1))

set_predicate GhFixedDecodeRows / ghFixedDecodeRows_m (w R f g X z) in M :=
  ⟪∃ x ∈ R, ∃ y ∈ R, kpair0_sat_l(z,x,y) ∧ ∃ p ∈ X, GhCodePair(w,f,g,x,y,p)⟫

theorem gh_fixed_decode_rows_delta {n} (w R f g X z : Term n) :
    (ghFixedDecodeRows_m w R f g X z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (gh_ready_pair_delta ..))))

include Z W in
theorem gh_fixed_decode_rows {ω x y t : N.Domain} :
    GhCodePair ω h u x y t ↔
      GhCodePair (e.map ω) (e.map h) (e.map u) (e.map x) (e.map y) (e.map t) := by
  let ρ : Env N 6 := ⟨fun i => [ω,h,u,x,y,t].get i,fun _ => ω⟩
  exact (ghCodePair_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5)).symm.trans ((delta0_image_l e.map e.inj e.full (gh_ready_pair_delta ..) ρ).trans
    (ghCodePair_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5)))

include real low ad ar out seed tu ready in
set_option maxHeartbeats 2000000 in
/-- Every binary relation in the smaller universe has a genuine copy
in the ready carrier. Only the relation on the real square is copied. -/
theorem gh_fixed_smaller_real_rows (F : N.Domain) :
    ∃ H, M.mem H U ∧ ∀ x y, M.mem x (e.map r) → M.mem y (e.map r) →
      (Rd_entry_d x y H ↔ Rd_entry_d x y (e.map F)) := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W low.1
  obtainₛ D,cut := ⟪p ∈ r | ∃ x ∈ r, ∃ y ∈ r, GhCodePair(v,f,g,x,y,p) ∧
    rd_entry0_sat_l(x,y,F)⟫ using (kp_pair_l (ZF.modelsKP W))
  have du := gh_fixed_smaller_real_set Z W e real low ad ar out seed tu su ready
    (p:=D) (fun p pd => ((cut p).mp pd).1)
  obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z tu su ready
  have ru := (gh_basis_in_actual_ready Z real seed tu su ready).1
  have vu := ja_ordinal_subset_l P₀ seed.transitive lev.1 lev.2 (e.map v)
    (gh_native_ready_above_omega Z real seed lev tu su ready)
  have fu := tu _ ru _ (e.mem.mpr ((low.2 f).mpr (fn0_function_l k idx.fst)))
  have gu := tu _ ru _ (e.mem.mpr ((low.2 g).mpr (fn0_function_l k idx.snd)))
  obtain ⟨P,pu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) ru ru
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghFixedDecodeRows_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ gh_fixed_decode_rows_delta .. }
  let ρ : Env M 5 := ⟨fun i => [e.map v,e.map r,e.map f,e.map g,e.map D].get i,fun _ => e.map r⟩
  obtain ⟨H,hu,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev pu φ ρ
    (Fin.cases vu (Fin.cases ru (Fin.cases fu (Fin.cases gu (Fin.cases du (fun i => i.elim0))))))
  have test z : φ.toUnarySchema.denote ρ z ↔
      GhFixedDecodeRows (e.map v) (e.map r) (e.map f) (e.map g) (e.map D) z := by
    simp only [φ,schema_eval,ghFixedDecodeRows_sat_l Z.1]
    rfl
  refine ⟨H,hu,?_⟩
  intro a b ar' br'
  obtain ⟨x,xr,rfl⟩ := (e.full r a).mp ar'
  obtain ⟨y,yr,rfl⟩ := (e.full r b).mp br'
  have rows := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 x y F
  have rf t (tr : N.mem t r) := fn0_of_function_l k ((low.2 t).mp tr)
  constructor
  · rintro ⟨z,xy,zh⟩
    obtain ⟨a,_,b,_,ab,t,td,code⟩ := (test z).mp ((read z).mp zh).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ab
    obtain ⟨c,cd,rfl⟩ := (e.full D t).mp td
    obtain ⟨_,a,ar'',b,br'',pair,hit⟩ := (cut c).mp cd
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj W idx (rf _ xr) (rf _ yr) (rf _ ar'') (rf _ br'')
      ((gh_fixed_decode_rows Z W e).mpr code) pair
    exact rows.mp hit
  intro hit
  obtain ⟨c,pair⟩ := gh_codePair_exists W low.1 idx (rf _ xr) (rf _ yr)
  have cd := (cut c).mpr ⟨(low.2 c).mpr (fn0_function_l k pair.1),x,xr,y,yr,pair,rows.mpr hit⟩
  obtain ⟨z,h⟩ := J.total (e.map x) (e.map y)
  exact ⟨z,h,(read z).mpr ⟨(prod z).mpr ⟨_,ar',_,br',h⟩,
    (test z).mpr ⟨_,ar',_,br',h,e.map c,e.mem.mpr cd,(gh_fixed_decode_rows Z W e).mp pair⟩⟩⟩

#print axioms gh_fixed_smaller_real_set
#print axioms gh_fixed_smaller_real_rows

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
