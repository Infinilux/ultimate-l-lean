import UltimateL_WoodinGHScottGlue
import UltimateL_RelativeTrace

/-! Assemble the uniquely determined local collapses. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z
variable {ω : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (dc : Dc_d J ω) (cc : Ed_complete_d κ κ U)

open UltimateL.Sealing

include hw wk dc choice ultra cc in
theorem gh_nu_map : ∃ e : FullMap (N) M, ∀ s : Nu_rep_m J κ,
    GhNuValue (M := M) κ U s.graph (e.map (nu_class_l J ultra.1 s)) := by
  have get (p : (N).Domain) : ∃ x, ∀ s : Nu_rep_m J κ, nu_class_l J ultra.1 s = p →
      GhNuValue (M := M) κ U s.graph x := by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep p
    obtain ⟨x,hx⟩ := gh_nu_value Z hw wk dc ultra cc s
    refine ⟨x,fun t eq => ?_⟩
    obtain ⟨y,hy⟩ := gh_nu_value Z hw wk dc ultra cc t
    exact (gh_nu_compare Z ultra (gh_nu_correct Z choice ultra y) hy hx).mp eq ▸ hy
  let f (p : (N).Domain) := Classical.choose (get p)
  have val (s : Nu_rep_m J κ) : GhNuValue (M := M) κ U s.graph (f (nu_class_l J ultra.1 s)) :=
    Classical.choose_spec (get _) s rfl
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨s,rfl⟩ := Quotient.exists_rep p
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    exact (gh_nu_compare Z ultra (gh_nu_correct Z choice ultra _) (val s) (val t)).mpr eq
  refine ⟨⟨f,inj,?_⟩,val⟩
  intro p y
  obtain ⟨s,rfl⟩ := Quotient.exists_rep p
  constructor
  · intro h
    obtain ⟨t,v,m⟩ := gh_nu_down Z ultra (val s) h
    exact ⟨_,m,(gh_nu_compare Z ultra (gh_nu_correct Z choice ultra _) (val t) v).mp rfl⟩
  · rintro ⟨q,m,rfl⟩
    obtain ⟨t,eq,z,h,v⟩ := gh_nu_up Z ultra (val s) m
    subst q
    exact ((gh_nu_compare Z ultra (gh_nu_correct Z choice ultra _) v (val t)).mp rfl) ▸ h

#print axioms gh_nu_map
end UltimateL.Intro.RankMarker
