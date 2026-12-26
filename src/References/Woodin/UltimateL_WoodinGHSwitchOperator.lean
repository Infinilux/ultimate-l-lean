import UltimateL_WoodinGHOperations

/-! Align the two ordinals before looking at the first digit. This
avoids a product of towers and any choice of sequences of measures. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

variable {d : M.Domain} (zero : ∀ i, ¬ M.mem i d) (dw : M.mem d w)
    {other : M.Domain → M.Domain → Prop}

include real ad dc th index ox cover zero dw in
set_option maxHeartbeats 1700000 in
theorem gh_switch_graph (a : GhContinuousMap Z w θ I X p T E)
    (b : GhContinuousMap Z w θ I X p U L) :
    ∃ V D, GhContinuousMap Z w θ I X p V D ∧
      ∀ F W, Rd_entry_d F W V → GhSwitchPair (M := M) I d T U F W := by
  let φ : BinarySchema 4 := ⟨closedₛ ghSwitchPair_m (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [I,d,T,U].get i,fun _ => w⟩
  have sat F W : φ.denote ρ F W ↔ GhSwitchPair I d T U F W := by
    simp only [φ,schema_read,ghSwitchPair_sat_l Z.1]
    rfl
  have hw := real.1
  have oi := gh_words_od Z hw (od_ordinal_l Z (hw.isOrdinal K)) index
  have od : ∀ i, Od_d (ρ.bound i) := Fin.cases oi
    (Fin.cases (od_ordinal_l Z ((hw.isOrdinal K).mem dw))
    (Fin.cases a.1.2.1 (Fin.cases b.1.2.1 (fun i => i.elim0))))
  have total F (fx : M.mem F X) : ∃ W, GhSwitchPair (M := M) I d T U F W := by
    obtain ⟨A,fa⟩ := gh_operation_value Z a fx
    obtain ⟨B,fb⟩ := gh_operation_value Z b fx
    obtain ⟨W,k⟩ := gh_switch_table Z (gh_operation_out Z a fa) (gh_operation_out Z b fb) d
    exact ⟨W,A,B,fa,fb,k⟩
  have unique F (_ : M.mem F X) W W' (h : GhSwitchPair (M := M) I d T U F W)
      (k : GhSwitchPair (M := M) I d T U F W') : W = W' := by
    obtain ⟨_,tf⟩ := a.1.2.2.1
    obtain ⟨_,uf⟩ := b.1.2.2.1
    obtain ⟨A,B,fa,fb,sw⟩ := h
    obtain ⟨A',B',fa',fb',sw'⟩ := k
    obtain rfl := (fn0_function_l K tf).1.2 _ _ _ fa fa'
    obtain rfl := (fn0_function_l K uf).1.2 _ _ _ fb fb'
    exact gh_switch_eq Z sw sw'
  obtain ⟨_,V,vf,ov,read⟩ := gh_table Z φ hw ρ _ sat ox od total unique
  have out F W (fw : Rd_entry_d F W V) : GhSwitchPair (M := M) I d T U F W :=
    ((read F W).mp fw).2
  obtain ⟨D,op⟩ := gh_transform Z real ad dc th index a.1.1 vf ov cover (by
    intro F W fw
    obtain ⟨A,B,fa,fb,sw⟩ := out F W fw
    exact gh_switch_tower Z hw zero dw index (gh_operation_out Z a fa) (gh_operation_out Z b fb) sw)
  exact ⟨V,D,⟨op,gh_switch_uniform Z hw a.2 b.2 out⟩,out⟩

include real ad dc th index ox cover zero dw in
theorem gh_switch_negative (a : GhComputes Z w θ I X test)
    (b : GhComputes Z w θ I X other) :
    GhComputes Z w θ I X (fun F x =>
      (Rd_entry_d d d x → ¬ test F x) ∧ (¬ Rd_entry_d d d x → ¬ other F x)) := by
  obtain ⟨r,rt,one⟩ := gh_negate_above Z real ad dc th index ox cover a
  obtain ⟨s,st,two⟩ := gh_negate_above Z real ad dc th index ox cover b
  obtain ⟨p,small,rp,sp⟩ := gh_max_nat Z th.1 rt st
  obtain ⟨T,E,ta,law⟩ := one p small rp
  obtain ⟨U,L,tb,law'⟩ := two p small sp
  obtain ⟨V,D,op,read⟩ := gh_switch_graph Z real ad dc th index ox cover zero dw ta tb
  refine ⟨p,V,D,op,?_⟩
  intro F W fw x xf
  obtain ⟨A,B,fa,fb,sw⟩ := read F W fw
  have split := gh_switch_accept Z real.1 zero dw index (gh_operation_out Z ta fa)
    (gh_operation_out Z tb fb) sw xf
  by_cases hit : Rd_entry_d d d x
  · exact ((split.1 hit).trans (law F A fa x xf)).trans
      ⟨fun h => ⟨fun _ => h,fun k => (k hit).elim⟩,fun h => h.1 hit⟩
  · exact ((split.2 hit).trans (law' F B fb x xf)).trans
      ⟨fun h => ⟨fun k => (hit k).elim,fun _ => h⟩,fun h => h.2 hit⟩

#print axioms gh_switch_graph
#print axioms gh_switch_negative
end UltimateL.Intro.RankMarker
