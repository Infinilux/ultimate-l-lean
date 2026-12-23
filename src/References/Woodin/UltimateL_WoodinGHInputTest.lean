import UltimateL_WoodinGHClosedTest

/-! The input table itself, constant tests and pullback through a closed relation. -/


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


include Z in
theorem gh_od_identity {Y : M.Domain} (hw : M.IsOmega w) (oy : Od_d Y) :
    ∃ B T, Fn0_d Y B T ∧ Od_d T ∧ ∀ x y, Rd_entry_d x y T ↔ M.mem x Y ∧ x = y := by
  let φ : BinarySchema 0 := ⟨closedₛ ghEqual_m (.bound 1) .newest⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  refine gh_table Z φ hw ρ (fun x y => x = y) ?_ oy (fun i => i.elim0)
    (fun x _ => ⟨x,rfl⟩) (fun _ _ _ _ h k => h.symm.trans k)
  intro x y
  simp only [φ,schema_eval,ghEqual_sat_l Z.1]
  rfl

include real ad dc th pt index ox cover in
theorem gh_input_test (fam : GhFamily (M := M) w P I D X) :
    GhComputes Z w θ I X (GhAccept (M := M) w P) := by
  obtain ⟨Y,T,tf,ot,rd⟩ := gh_od_identity Z real.1 ox
  obtain ⟨E,tr⟩ := gh_transform Z real ad dc th index pt tf ot cover (by
    intro F A fa
    obtain ⟨fx,rfl⟩ := (rd F A).mp fa
    exact ((fam F).mp fx).2)
  refine ⟨P,T,E,⟨tr,gh_local_uniform ?_⟩,?_⟩
  · intro F A G B s fa gb
    rw [← ((rd F A).mp fa).2,← ((rd G B).mp gb).2]
    exact id
  · intro F A fa x _
    rw [((rd F A).mp fa).2]

include real ad dc th index ox cover in
theorem gh_false_test (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (fun _ _ => False) := by
  apply gh_compute_congr Z (gh_compute_and Z real ad dc th index ox cover op
    (gh_negate Z real ad dc th index ox cover op))
  exact fun _ _ _ _ => ⟨fun h => h.2 h.1,False.elim⟩

include real ad dc th index ox cover in
theorem gh_closed_ex {S : M.Domain → M.Domain → Prop} (oh : Od_d H)
    (read : ∀ x y, Fn0_d w w x → Fn0_d w w y → (Rd_entry_d x y H ↔ S x y))
    (cl : GhPairClosed (M := M) w S) (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (fun F x => ∃ y, Fn0_d w w y ∧ S x y ∧ test F y) := by
  obtain ⟨B,ob,h⟩ := gh_closed_test Z real index oh read cl
  apply gh_compute_congr Z (gh_existential Z real ad dc th index ox cover ob op)
  exact fun _ _ x xf => exists_congr fun y => and_congr_right fun yf =>
    and_congr (h x y xf yf) Iff.rfl

#print axioms gh_od_identity
#print axioms gh_input_test
#print axioms gh_false_test
#print axioms gh_closed_ex
end UltimateL.Intro.RankMarker
