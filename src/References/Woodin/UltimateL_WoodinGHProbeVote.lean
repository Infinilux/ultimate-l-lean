import UltimateL_WoodinGHRealProbe

/-! A countably complete ultrafilter cannot yield a new real pattern.
All the decisions of a fixed response are realized by one point. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable (ultra : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (sub : M.MemberSubset X D)

set_predicate GhVote / ghVote_m (G v U) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, ∃ B, rd_entry0_sat_l(v,B,G) ∧ d ∈ B⟫

set_predicate GhDecision / ghDecision_m (w R L G c k U) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, GhProbe(w,R,L,G,c,k,d)⟫

include real in
theorem gh_decision_iff {p v : M.Domain}
    (pr : M.mem p R) (vr : M.mem v R) (key : GhProbeKey (M := M) w c n p)
    (run : GhRun (M := M) L c p v)
    (unique : ∀ y, M.mem y R → GhRun (M := M) L c p y → v = y) :
    GhDecision (M := M) w R L G c n U ↔ GhVote (M := M) G v U := by
  refine ⟨?_,fun ⟨A,au,h⟩ => ⟨A,au,fun d da => ⟨p,pr,key,v,vr,run,h d da⟩⟩⟩
  rintro ⟨A,au,h⟩
  refine ⟨A,au,fun d da => ?_⟩
  obtain ⟨q,qr,key',y,yr,run',hit⟩ := h d da
  obtain rfl := gh_probe_key_unique Z real pr qr key key'
  obtain rfl := unique y yr run'
  exact hit

include Z ultra cc in
set_option maxHeartbeats 1400000 in
theorem gh_decisions_realized
    (bits : ∀ k, M.mem k w → (GhBit Z w N r k ↔ GhDecision (M := M) w R L G c k U)) :
    ∃ d, M.mem d X ∧ GhPattern Z w R N L G c d r := by
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtainₛ (point) h,hf,read := ⟪k ∈ w ↦ A ∈ U | ∀ d, d ∈ A ↔ d ∈ X ∧
    (GhBit(w,N,r,k) ↔ GhProbe(w,R,L,G,c,k,d))⟫ using J
  case value =>
    intro k kw
    obtainₛ A,all := ⟪d ∈ X | GhBit(w,N,r,k) ↔ GhProbe(w,R,L,G,c,k,d)⟫ using J
    have ax : M.MemberSubset A X := fun d da => ((all d).mp da).1
    have au : M.mem A U := by
      by_cases yes : GhBit Z w N r k
      · obtain ⟨B,bu,hit⟩ := (bits k kw).mp yes
        exact ultra.1.2.2.1 B A bu (fun d db => (all d).mpr
          ⟨ultra.1.1 B bu d db,fun _ => hit d db,fun _ => yes⟩) ax
      obtainₛ C,test := ⟪d ∈ X | GhProbe(w,R,L,G,c,k,d)⟫
      obtainₛ B,cut := ⟪d ∈ X | d ∉ C⟫
      have bu := (maximal_decides_d K pow ultra (show M.MemberSubset C X from
        fun d dd => ((test d).mp dd).1) cut).resolve_left fun cu =>
          yes ((bits k kw).mpr ⟨C,cu,fun d dd => ((test d).mp dd).2⟩)
      refine ultra.1.2.2.1 B A bu (fun d db => ?_) ax
      obtain ⟨dx,miss⟩ := (cut d).mp db
      exact (all d).mpr ⟨dx,fun b => (yes b).elim,fun p => (miss ((test d).mpr ⟨dx,p⟩)).elim⟩
    exact ⟨A,au,all,fun B b => Z.1.eq_of_same_members _ _ fun d => (all d).trans (b d).symm⟩
  obtain ⟨d,dx,meet⟩ := cc h (fn0_of_function_l K hf)
  refine ⟨d,dx,fun k kw => ?_⟩
  obtain ⟨A,_,ka⟩ := hf.2.2 k kw
  exact ((((read k A).mp ka).2 d).mp (meet k A kw ka)).2

#print axioms gh_decision_iff
#print axioms gh_decisions_realized
end UltimateL.Intro.RankMarker
