import UltimateL_WoodinGHCutSupport

/-! Code an assignment as the membership relation of its rows. The code
is formed in the larger carrier using one lower transitive set and the
assignment itself. This uses only rudimentary closure and transitivity there. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

set_predicate GhPackEntry / ghPackEntry_m (w X f p) in M :=
  ⟪∃ i ∈ w, ∃ v ∈ X, kpair0_sat_l(p,i,v) ∧ ∃ y ∈ X, rd_entry0_sat_l(i,y,f) ∧ v ∈ y⟫

theorem gh_pack_entry_delta {n} (w X f p : Term n) :
    (ghPackEntry_m w X f p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))

set_option maxHeartbeats 1500000 in
theorem gh_pack_graph (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (ly : M.mem L Y) (tl : M.TransitiveSet L)
    (wl : M.mem w L) (xl : M.mem X L) (pl : M.mem P L)
    (prod : M.IsCartesianProduct J P w X)
    (fy : M.mem f Y) (ff : M.IsSetFunctionFromTo J f w X) :
    ∃ H, M.mem H Y ∧ ∀ p, M.mem p H ↔ GhPackEntry (M:=M) w X f p := by
  have sub : M.MemberSubset f L := by
    intro p pf
    obtain ⟨i,y,pair⟩ := ff.1.1 p pf
    have iy : Rd_entry_d i y f := ⟨p,pair,pf⟩
    exact tl P pl p ((prod p).mpr ⟨i,ff.input_mem_of_pairMember iy,y,ff.output_mem_of_pairMember iy,pair⟩)
  obtain ⟨B,by',tb,lb,fb⟩ := rd_bounded_enclosed_l K ry ly tl fy sub
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghPackEntry_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_pack_entry_delta .. }
  let ρ : Env M 3 := ⟨fun i => [w,X,f].get i,fun _ => w⟩
  obtain ⟨H,hy,read⟩ := rd_separation_l K ry ty by' tb ψ ρ
    (Fin.cases (lb w wl) (Fin.cases (lb X xl) (Fin.cases fb (fun i => i.elim0)))) (lb P pl)
  refine ⟨H,hy,fun p => ?_⟩
  have val : M.mem p H ↔ M.mem p P ∧ GhPackEntry (M:=M) w X f p := by
    rw [read]
    simp only [ψ,schema_eval,ghPackEntry_sat_l Z.1]
    rfl
  rw [val]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,iw,v,vx,pair,_⟩ := h
  exact (prod p).mpr ⟨i,iw,v,vx,pair⟩

#print axioms gh_pack_entry_delta
#print axioms gh_pack_graph
end UltimateL.Intro.RankMarker
