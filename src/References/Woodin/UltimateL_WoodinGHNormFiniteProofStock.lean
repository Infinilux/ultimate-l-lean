import UltimateL_WoodinGHNormFiniteTraceStock
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! Actual internal set of every internally finite subset of a specified
successor object. This includes all nonstandard finite proof DAGs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 850000

private set_predicate RangeRow / rangeRow_m (w B S p) in M :=
  ⟪∃ x ∈ B, ∃ f ∈ S, kpair0_sat_l(p,x,f) ∧ ∃ i ∈ w, rd_entry0_sat_l(i,x,f)⟫

include Z in
theorem gh_norm_successor_finite_proof_stock {w V U B : M.Domain} (hw : M.IsOmega w)
    (tv : M.TransitiveSet V) (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (wu : M.mem w U)
    (step : Jh_step_d V U) (bu : M.mem B U) :
    ∃ Y, M.mem Y U ∧ ∀ E, M.mem E Y ↔ M.MemberSubset E B ∧ Finite_d J w E := by
  have ur := (jh_step_spec_l K₁ step).1
  obtain ⟨S,su,words⟩ := gh_norm_successor_finite_trace_stock Z hw tv rud wv wu step bu
  obtain ⟨D,du,prod⟩ := gh_club_product Z ur bu su
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ rangeRow_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 3 := ⟨fun i=>[w,B,S].get i,fun _=>B⟩
  obtain ⟨T,tu,hT⟩ := gh_norm_successor_separation Z tv step du φ ρ (Fin.cases wu (Fin.cases bu (Fin.cases su (fun i=>i.elim0))))
  have cut p : M.mem p T ↔ M.mem p D ∧ RangeRow (M:=M) w B S p := by
    rw [hT];simp only [φ,schema_eval,rangeRow_sat_l Z.1];rfl
  have edge x f (fs : M.mem f S) : Rd_entry_d x f T ↔ ∃ i, Rd_entry_d i x f := by
    obtain ⟨n,nw,fn⟩ := (words f).mp fs
    constructor
    · rintro ⟨p,c,pt⟩
      obtain ⟨_,x',_,f',_,c',i,_,ix⟩ := (cut p).mp pt
      obtain ⟨rfl,rfl⟩ := J.injective c c'
      exact ⟨i,ix⟩
    · rintro ⟨i,ix⟩
      have xb := fn.output_mem_of_pairMember ix
      obtain ⟨p,c⟩ := J.total x f
      exact ⟨p,c,(cut p).mpr ⟨(prod p).mpr ⟨x,xb,f,fs,c⟩,x,xb,f,fs,c,i,hw.transitive K n nw i (fn.input_mem_of_pairMember ix),ix⟩⟩
  obtain ⟨Y,yu,fy⟩ := ur.exists_l K .fibers tu su tu
  have yr E : M.mem E Y ↔ ∃ f, M.mem f S ∧ M.IsRangeOf J E f := by
    refine (fy E).trans ⟨?_,?_⟩
    · rintro ⟨f,fs,read⟩
      exact ⟨f,fs,fun x=>(read x).trans (edge x f fs)⟩
    · rintro ⟨f,fs,read⟩
      exact ⟨f,fs,fun x=>(read x).trans (edge x f fs).symm⟩
  refine ⟨Y,yu,fun E=>(yr E).trans ⟨?_,?_⟩⟩
  · rintro ⟨f,fs,rr⟩
    obtain ⟨n,nw,fn⟩ := (words f).mp fs
    have into : M.IsSetFunctionFromTo J f n E := ⟨fn.1,fn.2.1,fun i inn=>by
      obtain ⟨x,_,ix⟩ := fn.2.2 i inn
      exact ⟨x,(rr x).mpr ⟨i,ix⟩,ix⟩⟩
    exact ⟨fun a ae=>((rr a).mp ae).elim fun _ ix=>fn.output_mem_of_pairMember ix,
      ZF.finite_image_l J Z hw ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _=>id)⟩ into
        (fun x xe=>((rr x).mp xe).imp fun i h=>⟨fn.input_mem_of_pairMember h,h⟩)⟩
  · rintro ⟨eb,n,nw,f,inj⟩
    by_cases yes : ∃a,M.mem a E
    · obtain ⟨a,aa⟩ := yes
      obtain ⟨g,gf,back⟩ := ZF.injection_retract_l J Z inj (fun _ => id) aa
      exact ⟨g,(words g).mpr ⟨n,nw,gf.mono_target_l J eb⟩,fun x=>⟨fun xe=>(inj.1.2.2 x xe).imp
        (fun i h=>back x i h.2),fun ⟨_,h⟩=>gf.output_mem_of_pairMember h⟩⟩
    · obtain ⟨e,ee,ew⟩ := hw.1.1
      have ff : M.IsSetFunctionFromTo J e e B := ⟨(Structure.IsSequenceOfLength.empty J ee).2.1,
        (Structure.IsSequenceOfLength.empty J ee).2.2,fun i ie=>(ee i ie).elim⟩
      exact ⟨e,(words e).mpr ⟨e,ew,ff⟩,fun x=>iff_of_false (fun xe=>yes ⟨x,xe⟩)
        (fun ⟨i,h⟩=>ee i (ff.input_mem_of_pairMember h))⟩

#print axioms gh_norm_successor_finite_proof_stock
end UltimateL.Intro.RankMarker
