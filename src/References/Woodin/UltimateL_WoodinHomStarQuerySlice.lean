import UltimateL_WoodinHomStarCatalog

/-! # A single transitive Jensen slice computes the bounded catalog

Do not evaluate the unbounded formula `Query` in a cut. Instead capture
the actual full relative model's answer table with all its arguments.
Each answer is then read by bounded membership and pair checks in the
same slice. -/
namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v t
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate JensenQueryRead / jensenQueryRead_m (Y F b q A) in M using Z.1 :=
  ⟪b ∈ Y ∧ q ∈ Y ∧ A ∈ Y ∧ ∃ k ∈ Y, kpair0_sat_l(k,b,q) ∧ rd_entry0_sat_l(k,A,F)⟫

/-- Capture one exact output graph, its domain, values, and all
parameters in a single Jensen level. The same bounded read gives
every original query row of that graph. -/
theorem relative_output_graph_in_one_jensen_slice {w R Γ S : M.Domain}
    (real : Baire_d I w R) (top : TopGamma (M:=M) w R Γ) (s : Seed (M:=M) Γ R S) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    let J := kp_pair_l (ZF.modelsKP W)
    ∃ β Q D F : L.Domain, L.IsOrdinal β ∧ L.IsCartesianProduct J Q (gamma Z s) β ∧
      L.IsPowerSetOf D (s.real Z) ∧ L.IsSetFunctionFromTo J F Q D ∧
      L.IsSetSurjectiveOnto J F Q D ∧
      ∃ α Y : M.Domain, Ja_d S α Y ∧ M.TransitiveSet Y ∧
        M.mem Γ Y ∧ M.mem R Y ∧ M.mem β.val Y ∧ M.mem Q.val Y ∧ M.mem D.val Y ∧ M.mem F.val Y ∧
        ∀ b q A : L.Domain, L.mem b (gamma Z s) → L.mem q β →
          (JensenQueryRead (M:=M) Y F.val b.val q.val A.val ↔ Output W (s.real Z) (gamma Z s) b q A) := by
  let L := relativeModel Z S
  let K := ZF.models_kpi_l Z
  let W := la_model_zf_l S Z s.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  have inner := la_inner_l Z s.transitive
  let j : FullMap L M := ⟨Subtype.val,inner.inj,inner.full⟩
  obtain ⟨β,Q,D,F,ob,prod,pow,fn,onto,graph⟩ := bounded_relative_output_graph Z real top s
  let data : Fin 6 → L.Domain := fun i => [gamma Z s,s.real Z,β,Q,D,F].get i
  obtain ⟨α,Y,layer,covers⟩ := la_finite_bound_l S K (fun k => (data k).val) (fun k => (data k).property)
  have tr := ja_transitive_l S K s.transitive layer.2
  refine ⟨β,Q,D,F,ob,prod,pow,fn,onto,α,Y,layer,tr,covers 0,covers 1,covers 2,covers 3,covers 4,covers 5,?_⟩
  intro b q A bg qb
  obtain ⟨t,tp⟩ := J.total b q
  have ti := image_kpair_l j.map j.full tp
  have edge := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP W)) Z.1 t A F
  have tQ : L.mem t Q := (prod t).mpr ⟨b,bg,q,qb,tp⟩
  constructor
  · rintro ⟨_,_,_,u,_,up,entry⟩
    have eq := kpair_unique_l M Z.1 up ti
    exact (graph b q t A bg qb tp).mp (edge.mpr (eq ▸ entry))
  · intro out
    have r := (graph b q t A bg qb tp).mpr out
    exact ⟨tr Γ (covers 0) _ (j.mem.mpr bg),
      tr β.val (covers 2) _ (j.mem.mpr qb),
      tr D.val (covers 4) _ (j.mem.mpr (fn.output_mem_of_pairMember r)),
      t.val,tr Q.val (covers 3) _ (j.mem.mpr tQ),ti,edge.mp r⟩

#print axioms relative_output_graph_in_one_jensen_slice
end UltimateL.Intro.WeakCollapse
