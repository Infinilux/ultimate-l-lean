import RouteAInPlaceTable
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Closure
import YesMetaZFC.SetTheory.InnerModel.Separation.Tuple

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Internal Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (K : M.Models KP)
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (ne : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "J" => kp_pair_l K
local_alias "N" => rt_model_l T ne

include K rud in
theorem pair_inside : ∀ a b, M.mem a T → M.mem b T → ∃ p, M.mem p T ∧ Pair_d M p a b :=
  fun _ _ ha hb => rud.exists_l K .pair ha hb ha
local_alias "I" => rt_pair_l tr ne K.1 (pair_inside K rud)

/-- Intersection of a graph with (i × range H), constructed INSIDE T.
No powerset, separation, collection, KP or ZF in T is required. -/
theorem prefix_inside (i H : N.Domain) : ∃ P : N.Domain, (N).IsRestrictionOf I P H i := by
  obtain ⟨rr,rt,ran⟩ := rud.exists_l K .range H.property H.property H.property
  obtain ⟨C,ct,prod⟩ := rud.exists_l K .prod i.property rt i.property
  obtain ⟨D,dt,diff⟩ := rud.exists_l K .diff H.property ct H.property
  obtain ⟨P,pt,sub⟩ := rud.exists_l K .diff H.property dt H.property
  have law t : M.mem t P ↔ M.mem t H.val ∧ M.mem t C := by
    refine (sub t).trans ?_
    exact ⟨fun ⟨h,k⟩ => ⟨h,Classical.byContradiction fun nh => k ((diff t).mpr ⟨h,nh⟩)⟩,
      fun ⟨h,k⟩ => ⟨h,fun td => ((diff t).mp td).2 k⟩⟩
  refine ⟨⟨P,pt⟩,(rt_restriction_l K.1 (KP.exists_pair K) tr ne (pair_inside K rud) _ _ _).mpr ?_⟩
  constructor
  · intro t tp
    obtain ⟨a,b,ha,hb,kp⟩ := (prod t).mp ((law t).mp tp).2
    exact ⟨a,b,kp⟩
  · intro a b
    constructor
    · rintro ⟨p,hp,pp⟩
      obtain ⟨a',b',ha,_,kp⟩ := (prod p).mp ((law p).mp pp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp kp
      exact ⟨ha,p,hp,((law p).mp pp).1⟩
    · rintro ⟨ha,p,hp,ph⟩
      have br : M.mem b rr := (ran b).mpr ⟨a,p,hp,ph⟩
      exact ⟨p,hp,(law p).mpr ⟨ph,(prod p).mpr ⟨a,b,ha,br,hp⟩⟩⟩

theorem inplace_iff_native_inside (X R E F m H : N.Domain) :
    InPlaceRows I X R E F m H ↔ Seval_d I X R E F m H :=
  ⟨fun a => inplace_implies_native I (rt_model_ext_l K.1 tr ne) a
    (fun i _ => prefix_inside K tr ne rud i H),
   native_implies_inplace I (rt_model_ext_l K.1 tr ne)⟩

#print axioms prefix_inside
#print axioms inplace_iff_native_inside
end UltimateL.RouteA
