import UltimateL_WoodinGHSlidingRelation
import UltimateL_WoodinGHBoundedAttractLength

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

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {l c η V : M.Domain}

set_predicate GhAttractCode / ghAttractCode_m (w f g Y u v) in M :=
  ⟪∃ c ∈ Y, GhCodePair(w,f,g,u,v,c)⟫

theorem gh_attract_code_delta {n} (w f g Y u v : Term n) :
    (ghAttractCode_m w f g Y u v).IsDelta0 :=
  .existsMem _ (gh_ordinal_pair_delta ..)

include Z in
theorem gh_attract_decode (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (ru : M.mem R U) (yu : M.mem Y U)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair (M:=M) w f g u v c →
      (M.mem c Y ↔ Rd_entry_d u v W)) :
    ∃ D, M.mem D U ∧ ∀ u v, M.mem u R → M.mem v R →
      (Rd_entry_d u v D ↔ Rd_entry_d u v W) := by
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) ru
  have fu := tu R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gu := tu R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ ghAttractCode_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ gh_attract_code_delta .. }
  let ρ : Env M 4 := ⟨fun i => [w,f,g,Y].get i,fun _ => w⟩
  obtain ⟨D,du,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ ru ru
    (Fin.cases wu (Fin.cases fu (Fin.cases gu (Fin.cases yu (fun i => i.elim0)))))
  refine ⟨D,du,fun u v ur vr => ?_⟩
  have read : Rd_entry_d u v D ↔ GhAttractCode (M:=M) w f g Y u v := by
    rw [cut,and_iff_right ur,and_iff_right vr]
    simp only [φ,schema_eval,ghAttractCode_sat_l Z.1]
    rfl
  rw [read]
  constructor
  · rintro ⟨c,cy,pack⟩
    exact (code u v c ur vr pack).mp cy
  intro uv
  obtain ⟨c,pack⟩ := gh_codePair_exists Z real.1 idx
    (fn0_of_function_l K ((real.2 u).mp ur)) (fn0_of_function_l K ((real.2 v).mp vr))
  exact ⟨c,(code u v c ur vr pack).mpr uv,pack⟩

include Z in
set_option maxHeartbeats 1250000 in
/-- It suffices that the original f,g real-set code is internal. W is
only ambient. Ranks here are for the given W itself on R. -/
theorem gh_attract_coded_wellfounded
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (yu : M.mem Y U)
    (code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair (M:=M) w f g u v c →
      (M.mem c Y ↔ Rd_entry_d u v W))
    (wf : Wf_rel_d (M:=M) R W) :
    ∃ η F, M.mem η U ∧ M.mem F U ∧ M.mem η ζ ∧ M.IsOrdinal η ∧
      M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
      GhAttractRank (M:=M) R W F := by
  have copy := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,_⟩ := copy
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have ru : M.mem R U := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tu S su R (tr p ps R ((pr R).mpr (.inr rfl)))
  obtain ⟨D,du,read⟩ := gh_attract_decode Z real idx lim tr lev ru yu code
  have dwf : Wf_rel_d (M:=M) R D := by
    intro C cr ne
    obtain ⟨u,uc,mn⟩ := wf C cr ne
    exact ⟨u,uc,fun y yc yu => mn y yc ((read y u (cr _ yc) (cr _ uc)).mp yu)⟩
  obtain ⟨η,F,eu,fu,ez,oe,ff,onto,rk⟩ := gh_attract_wellfounded Z real idx xr hard du dwf
  refine ⟨η,F,eu,fu,ez,oe,ff,onto,fun u i ur ui => ?_⟩
  obtain ⟨down,cof⟩ := rk u i ur ui
  refine ⟨fun y yr yu => down y yr ((read y u yr ur).mpr yu),fun j ji => ?_⟩
  obtain ⟨y,yr,yu,hy⟩ := cof j ji
  exact ⟨y,yr,(read y u yr ur).mp yu,hy⟩

#print axioms gh_attract_decode
#print axioms gh_attract_coded_wellfounded
end UltimateL.Intro.RankMarker
