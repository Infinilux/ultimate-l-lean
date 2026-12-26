import UltimateL_WoodinGHDenseChart
import UltimateL_WoodinGHBatchThread

/-! Read each digit of a continuous response from its values on a fixed dense chart. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {ω R f g : M.Domain} (real : Baire_d J ω R)

set_predicate GhDenseEval / ghDenseEval_m (ω R f g d c x y) in M :=
  ⟪∀ n ∈ ω, ∀ j ∈ ω, ∃ i ∈ ω, ∃ u ∈ R, ∃ v ∈ R,
    GhPackedRow(ω,f,g,d,i,u) ∧ GhPackedRow(ω,f,g,c,i,v) ∧
    (∀ k ∈ n, ∀ a ∈ ω, rd_entry0_sat_l(k,a,x) → rd_entry0_sat_l(k,a,u)) ∧
    ∀ a ∈ ω, rd_entry0_sat_l(j,a,y) → rd_entry0_sat_l(j,a,v)⟫

theorem ghDenseEval_delta {n} (w R f g d c x y : Term n) :
    (ghDenseEval_m w R f g d c x y).IsDelta0 :=
  .forallMem _ (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (ghPackedRow_delta ..) (.conj (ghPackedRow_delta ..)
      (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
        (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))

include real in
theorem gh_dense_codes (idx : Kc_index_d J ω f g) :
    ∃ d, M.mem d R ∧ ∀ F, Map (M := M) ω R F → ∃ c, M.mem c R ∧
      ∀ x y, M.mem x R → M.mem y R → (GhDenseEval ω R f g d c x y ↔ Rd_entry_d x y F) := by
  obtain ⟨D,df,dense⟩ := gh_dense_chart Z real
  obtain ⟨d,dr,read⟩ := gh_encode_packed_chart Z real idx df
  refine ⟨d,dr,fun F mf => ?_⟩
  have ff := fn0_function_l K mf.1
  obtainₛ E,ef,comp := ⟪F ∘ D⟫ via df, ff
  obtain ⟨c,cr,out⟩ := gh_encode_packed_chart Z real idx ef
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · intro h
    obtain ⟨b,br,xb⟩ := ff.2.2 x xr
    suffices b = y by exact this ▸ xb
    apply (fn0_of_function_l K ((real.2 b).mp br)).ext_l Z.1
      (fn0_of_function_l K ((real.2 y).mp yr))
    intro j jw
    obtain ⟨n,nw,law⟩ := mf.2 x xr b br xb j jw
    obtain ⟨i,iw,u,ur,v,vr,du,cv,init,match'⟩ := h n nw j jw
    obtain ⟨_,t,it,tv⟩ := (comp i v).mp ((out i v).mpr ⟨iw,cv⟩)
    obtain rfl := df.1.2 _ _ _ ((read i u).mpr ⟨iw,du⟩) it
    obtain ⟨a,_,ja⟩ := ((real.2 b).mp br).2.2 j jw
    obtain ⟨l,lw,jl⟩ := ((real.2 y).mp yr).2.2 j jw
    have av := law u ur v vr tv (fun k kn r kr =>
      init k kn r (((real.2 x).mp xr).output_mem_of_pairMember kr) kr) a ja
    obtain rfl := ((real.2 v).mp vr).1.2 j a l av (match' l lw jl)
    exact ⟨a,ja,jl⟩
  · intro xy n nw j jw
    obtain ⟨m,mw,law⟩ := mf.2 x xr y yr xy j jw
    obtain ⟨l,lw,nl,ml⟩ := gh_later Z real.1 nw mw
    obtain ⟨i,iw,u,ur,iu,near⟩ := dense x xr l lw
    obtain ⟨v,vr,uv⟩ := ff.2.2 u ur
    have ol := (real.1.isOrdinal K).mem lw
    exact ⟨i,iw,u,ur,v,vr,((read i u).mp iu).2,
      ((out i v).mp ((comp i v).mpr ⟨iw,u,iu,uv⟩)).2,
      fun k kn a _ => near k (ol.transitive n nl k kn) a,
      fun a _ => law u ur v vr uv (fun k km => near k (ol.transitive m ml k km)) a⟩

#print axioms ghDenseEval_delta
#print axioms gh_dense_codes
end UltimateL.Intro.RankMarker
