import UltimateL_WoodinGHTailDigits

/-! Boolean conjunction from two continuous operations with a common
domain. Append a query digit, select the negated test, then ask whether
some such digit gives a counterexample. -/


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

variable {other : M.Domain → M.Domain → Prop}

theorem gh_compute_congr (op : GhComputes Z w θ I X test)
    (eq : ∀ F, M.mem F X → ∀ x, Fn0_d w w x → (test F x ↔ other F x)) :
    GhComputes Z w θ I X other := by
  obtain ⟨p,T,E,tr,law⟩ := op
  obtain ⟨_,tf⟩ := tr.1.2.2.1
  exact ⟨p,T,E,tr,fun F A fa x xf => (law F A fa x xf).trans (eq F (tf.bound_l fa).1 x xf)⟩

def GhTailTest (w : M.Domain) (test : M.Domain → M.Domain → Prop) (F y : M.Domain) : Prop :=
  ∃ x, Fn0_d w w x ∧ GhTailPair (M := M) x y ∧ test F x

include real ad dc th index ox cover in
theorem gh_compute_tail (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (GhTailTest (M := M) w test) := by
  obtain ⟨B,C,_,oc,g⟩ := gh_tail_graphs Z real.1 index
  apply gh_compute_congr Z (gh_existential Z real ad dc th index ox cover oc op)
  intro F _ y yf
  exact exists_congr fun x => and_congr_right fun xf =>
    and_congr (gh_tail_guards Z real.1 index g xf yf).2 Iff.rfl

include Z in
theorem gh_tail_test {x y : M.Domain} (hw : M.IsOmega w) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (xy : GhTailPair (M := M) x y) :
    GhTailTest (M := M) w test F y ↔ test F x := by
  refine ⟨?_,fun h => ⟨x,xf,xy,h⟩⟩
  rintro ⟨z,zf,zy,t⟩
  exact gh_tail_eq Z hw zf yf xf zy xy ▸ t

include real ad dc th index ox cover in
set_option maxHeartbeats 1700000 in
theorem gh_compute_and (a : GhComputes Z w θ I X test)
    (b : GhComputes Z w θ I X other) :
    GhComputes Z w θ I X (fun F x => test F x ∧ other F x) := by
  have hw := real.1
  obtain ⟨d,zero,dw⟩ := hw.1.1
  obtain ⟨i,suc,iw⟩ := hw.1.2 d dw
  obtain ⟨B,C,ob,_,g⟩ := gh_tail_graphs Z hw index
  have branch := gh_switch_negative Z real ad dc th index ox cover zero dw
    (gh_compute_tail Z real ad dc th index ox cover a)
    (gh_compute_tail Z real ad dc th index ox cover b)
  have bad := gh_existential Z real ad dc th index ox cover ob branch
  apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover bad)
  intro F _ x xf
  constructor
  · intro none
    constructor
    · apply Classical.byContradiction
      intro no
      obtain ⟨y,yf,xy,hit⟩ := gh_cons Z hw xf zero dw dw
      exact none ⟨y,yf,(gh_tail_guards Z hw index g xf yf).1.mpr xy,
        fun _ h => no ((gh_tail_test Z hw xf yf xy).mp h),fun k => (k hit).elim⟩
    · apply Classical.byContradiction
      intro no
      obtain ⟨y,yf,xy,di⟩ := gh_cons Z hw xf zero dw iw
      have miss (hit : Rd_entry_d d d y) : False := by
        have eq := (fn0_function_l K yf).1.2 _ _ _ di hit
        exact zero d (eq ▸ suc.predecessor_mem)
      exact none ⟨y,yf,(gh_tail_guards Z hw index g xf yf).1.mpr xy,
        fun k => (miss k).elim,fun _ h => no ((gh_tail_test Z hw xf yf xy).mp h)⟩
  · rintro ⟨yes,yes'⟩ ⟨y,yf,guard,left,right⟩
    have xy := (gh_tail_guards Z hw index g xf yf).1.mp guard
    by_cases hit : Rd_entry_d d d y
    · exact left hit ⟨x,xf,xy,yes⟩
    · exact right hit ⟨x,xf,xy,yes'⟩

#print axioms gh_compute_congr
#print axioms gh_compute_tail
#print axioms gh_tail_test
#print axioms gh_compute_and
end UltimateL.Intro.RankMarker
