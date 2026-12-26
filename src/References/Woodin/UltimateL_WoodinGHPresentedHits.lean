import UltimateL_WoodinGHComputedHits

/-! From a single presentation obtain a positive OD solution
and HOD witnesses for every real query about that same solution. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded Pmax UltimateL.Intro.WeakCollapse
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "L" => kp_pair_l (ZF.modelsKP W)
variable {w r : H.Domain} {R θ P I D X Y F : M.Domain}
    (lower : Baire_d L w r) (real : Baire_d J w.val R)
    (ad : AD_d J) (dc : Dc_d J w.val) (th : Theta J R θ)
    (pt : M.mem P θ) (index : Fseq_space_d J w.val w.val I)
    (ox : Od_d X) (fam : GhFamily (M := M) w.val P I D X) (num : GhNumbered Z θ D)

include lower real ad dc th pt index ox fam num in
theorem gh_table_hits (fx : M.mem F X) (of' : Od_d F)
    (read : GhAcceptedSet (M := M) w.val R P F Y) (qs : List GhRealQuery) :
    GhFiniteHits Z r R Y qs := by
  intro n p _ v vr ne
  let e := ghHodIncl Z
  have up (i) : M.mem (v i).val R := real_image Z e.inj e.full W lower real (vr i)
  have cv := gh_family_cover Z real ad th index num fam
  obtain ⟨b,bh,bf,yes⟩ := gh_query_hits Z real ad dc th pt index ox cv fam fx of' read p
    (Subtype.val ∘ v) up (fun i => hod_od_l (v i).property) ne
  let x : H.Domain := ⟨b,bh⟩
  have xr := (lower.2 x).mpr (fn0_function_l (ZF.modelsKP W)
    ((rq_fn_image_l W Z e.map e.inj e.full w w x).mpr bf))
  exact ⟨x,xr,yes⟩

def GhHitsConclusion (r : H.Domain) (w R θ : M.Domain)
    (φ : Rt_form_m 3) (v : Fin 3 → M.Domain) : Prop :=
  ∃ B, M.MemberSubset B R ∧ Rt_truth_d B R φ v ∧ GhPositiveBelow Z w θ B ∧
    GhFiniteHits Z r R B (ghRealQueries φ)

include lower real ad dc th pt index ox fam num in
set_option maxHeartbeats 1100000 in
theorem gh_select_with_hits {x f g : M.Domain}
    (vr : ∀ j, M.mem ([x,f,g].get j) R) (vo : ∀ j, Od_d ([x,f,g].get j))
    (φ : Rt_form_m 3) (fx : M.mem F X)
    (read : GhAcceptedSet (M := M) w.val R P F Y)
    (yes : Rt_truth_d Y R φ (fun i => [x,f,g].get i)) :
    GhHitsConclusion Z r w.val R θ φ (fun i => [x,f,g].get i) := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have eq : ∀ B, GhRTFour (kc_rt_rename_m φ Fin.succ) B R x x f g ↔ Rt_truth_d B R φ v := by
    intro B
    let u : Fin 4 → M.Domain := fun i => [x,x,f,g].get i
    have same : u ∘ Fin.succ = v :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    exact (kc_rt_rename_truth_l φ Fin.succ B R u).trans (Iff.of_eq (congrArg (Rt_truth_d B R φ) same))
  obtain ⟨B,sub,pos,pass,G,gx,og,accepted⟩ := gh_select_template Z real ad dc th pt index ox fam num
    (x := x) (f := f) (g := g) (z := x) (vr 0) (vr 1) (vr 2) (vr 0)
    (vo 0) (vo 1) (vo 2) (vo 0) _ fx read ((eq Y).mpr yes)
  exact ⟨B,sub,(eq B).mp pass,pos,gh_table_hits Z lower real ad dc th pt index ox fam num gx og accepted _⟩

#print axioms gh_table_hits
#print axioms gh_select_with_hits
end UltimateL.Intro.RankMarker
