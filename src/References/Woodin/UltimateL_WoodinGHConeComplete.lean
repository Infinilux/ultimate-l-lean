import UltimateL_WoodinGHConeMeasure

/-! Countable completeness by packing the bases into one real.
The domain may be the full power set. The measure sees only
nonempty, internally countable subsets. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)
variable {D U : M.Domain} (pow : M.IsPowerSetOf D R)
    (law : GhMartin Z ω R N P o D U)

include real np pow law in
theorem gh_martin_complete (dc : Dc_d J ω) : FilterZF.Cc_d (M := M) ω D U := by
  intro F ff
  obtainₛ W,un := ⟪ω ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ GhBaseReal(ω,R,N,P,o,c,A)⟫ using J
  have total i (iw : M.mem i ω) : ∃ c, M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,base⟩ := (law A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,base⟩⟩
  obtain ⟨f,fn,pick⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨a,ar,all⟩ := gh_pack_sequence Z (P := P) (o := o) real np fn
  obtain ⟨S,h⟩ := gh_hull_exists Z (ω := ω) N P o ar
  refine ⟨S,(pow S).mpr h.2.1.1,?_⟩
  intro i A iw ia
  obtain ⟨c,_,ic⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ib,base⟩ := (read i c).mp (pick i c ic)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ib
  exact base a S h (all S h.2.1 h.1 i c ic)

include pow law in
theorem gh_martin_fine {c} (cr : M.mem c R) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → M.mem c S := by
  obtainₛ A,h := ⟪S ∈ D | c ∈ S⟫
  exact ⟨A,(law A).mpr ⟨fun S sa => ((h S).mp sa).1,c,cr,fun _ S gen cs =>
    (h S).mpr ⟨(pow S).mpr gen.2.1.1,cs⟩⟩,fun S sa => ((h S).mp sa).2⟩

include real np zero ow pow law in
theorem gh_martin_countable :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → M.MemberSubset S R ∧
      ∃ f, Fn0_d ω S f ∧ M.IsSetSurjectiveOnto J f ω S := by
  obtainₛ A,h := ⟪S ∈ D | ∃ x, GhGenerates(ω,R,N,P,o,x,S)⟫
  obtain ⟨a,_,_,_,tags⟩ := gh_tags Z real
  refine ⟨A,(law A).mpr ⟨fun S sa => ((h S).mp sa).1,a,tags.ar,fun x S gen _ =>
    (h S).mpr ⟨(pow S).mpr gen.2.1.1,x,gen⟩⟩,?_⟩
  intro S sa
  obtain ⟨_,_,gen⟩ := (h S).mp sa
  exact ⟨gen.2.1.1,gh_hull_enumeration Z real np zero ow gen⟩

#print axioms gh_martin_complete
#print axioms gh_martin_fine
#print axioms gh_martin_countable
end UltimateL.Intro.RankMarker
