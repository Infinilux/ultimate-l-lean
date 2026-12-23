import UltimateL_WoodinGHVoteBarrier
import UltimateL_WoodinGHAlmostChoice

/-! Turn a query with arbitrary finite real parameters into one internal
relation on words and reals. The construction needs no uniformization. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

private noncomputable def querySlots {k : Nat} : Fin (k+1) → Term (k+3) :=
  Fin.cases .newest (fun i => .bound i.succ.succ.succ)

private noncomputable def querySchema {k} (p : Rt_form_m (k+1)) : BinarySchema (k+1) :=
  ⟨closedₛ[rt_lower_closed_l p (.bound 1) (.bound 2) querySlots
    rfl rfl (Fin.cases rfl (fun _ => rfl))]
    rt_lower_m p (.bound 1) (.bound 2) querySlots⟩

include Z in
set_option maxHeartbeats 1600000 in
theorem gh_slice_relation (A R G f : M.Domain) {k} (p : Rt_form_m (k+1))
    (v : Fin k → M.Domain) :
    ∃ W, ∀ d y, Rd_entry_d d y W ↔ M.mem d A ∧ M.mem y R ∧
      ∀ Y, GhWordSlice (M := M) R G f d Y → Rt_truth_d Y R p (Fin.cases y v) := by
  obtainₛ T,pow := ⟪𝒫(R)⟫
  obtainₛ L,both := ⟪T ∪ R⟫
  let ρ : Env M (k+1) := ⟨Fin.cases R v,fun _ => R⟩
  obtain ⟨H,_,law⟩ := ZF.exists_setRelationOn_of_denote Z J (querySchema p) ρ L
  have truth (Y y : M.Domain) :
      (querySchema p).denote ρ Y y ↔ Rt_truth_d Y R p (Fin.cases y v) := by
    simp only [querySchema,schema_eval,rt_lower_sat_l Z.1]
    exact Iff.of_eq (congrArg (Rt_truth_d Y R p) (funext (Fin.cases rfl (fun _ => rfl))))
  obtainₛ V,un := ⟪A ∪ R⟫
  obtainₛ W,_rel,read := ⟪d,y ∈ V | d ∈ A ∧ y ∈ R ∧
    ∃ Y ∈ T, GhWordSlice(R,G,f,d,Y) ∧ rd_entry0_sat_l(Y,y,H)⟫
  refine ⟨W,fun d y => (read d y).trans ?_⟩
  constructor
  · rintro ⟨_,_,da,yr,Y,_,sl,yh⟩
    refine ⟨da,yr,?_⟩
    intro Y' sl'
    obtain rfl := gh_word_slice_unique Z sl sl'
    exact (truth Y y).mp ((law Y y).mp yh).2.2
  rintro ⟨da,yr,yes⟩
  obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
  have yt := (pow Y).mpr (fun x xy => ((sl x).mp xy).1)
  exact ⟨(un d).mpr (.inl da),(un y).mpr (.inr yr),da,yr,Y,yt,sl,
    (law Y y).mpr ⟨(both Y).mpr (.inl yt),(both y).mpr (.inr yr),(truth Y y).mpr (yes Y sl)⟩⟩

#print axioms gh_slice_relation
end UltimateL.Intro.RankMarker
