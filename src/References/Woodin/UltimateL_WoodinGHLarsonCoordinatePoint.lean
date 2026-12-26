import UltimateL_WoodinGHLarsonPointIncidence
import UltimateL_WoodinGHLarsonEncodeAtoms

/-! Convert the point-incidence properties of a numbered local poset
to actual binary atomic rows. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonLocalCodePoint (A P Q B τ T x d : M.Domain) : Prop where
  some : ∃ p, M.mem p A ∧ Rd_entry_d d p T
  isCondition : ∀ p, Rd_entry_d d p T → M.mem p A ∧ M.mem p P
  upward : ∀ p q, Rd_entry_d d p T → Rd_entry_d p q Q → Rd_entry_d d q T
  common : ∀ p q, Rd_entry_d d p T → Rd_entry_d d q T →
    ∃ r, M.mem r A ∧ Rd_entry_d d r T ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q
  hit : ∀ i C, M.mem i A → Rd_entry_d i C B →
    ∃ p, M.mem p A ∧ Rd_entry_d d p T ∧ M.mem p C
  digitWitness : ∀ i a, Rd_entry_d i a x →
    ∃ p, M.mem p A ∧ Rd_entry_d d p T ∧ GhLarsonNamePair τ p i a
  digitSound : ∀ p i a, Rd_entry_d d p T → GhLarsonNamePair τ p i a → Rd_entry_d i a x

include Z in
theorem gh_larson_atomic_point_of_local_code
    {w A V L T x d P Q B τ Pcode Bcode Ocode Rcode DigSpace Digit : M.Domain}
    (labels : GhLarsonAtomLabels Z w DigSpace Digit Pcode Bcode Ocode Rcode)
    (real : Fn0_d w w x) (dA : Rd_entry_d d A V)
    (view : GhLarsonAtomicView (M:=M) w A P Q B τ Pcode Bcode Ocode Rcode Digit
      (GhSliceLocalRel (M:=M) L d))
    (atomBounds : ∀ k p q, GhSliceLocalRel (M:=M) L d k p q → M.mem p A ∧ M.mem q A)
    (point : GhLarsonLocalCodePoint (M:=M) A P Q B τ T x d) :
    GhLarsonCoordinatePoint (M:=M) w V L T x d Pcode Bcode Ocode Rcode Digit := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,pa,dp⟩ := point.some
    exact ⟨A,p,dA,pa,dp⟩
  · intro p dp
    obtain ⟨pa,pp⟩ := point.isCondition p dp
    exact (view.condition p pa).mp pp
  · intro p q dp pq
    obtain ⟨pa,qa⟩ := atomBounds Ocode p q pq
    exact point.upward p q dp ((view.order p q pa qa).mpr pq)
  · intro p q dp dq
    obtain ⟨r,ra,dr,rp,rq⟩ := point.common p q dp dq
    exact ⟨A,r,dA,ra,dr,(view.order r p ra (point.isCondition p dp).1).mp rp,
      (view.order r q ra (point.isCondition q dq).1).mp rq⟩
  · intro i ii
    have ia := (atomBounds Bcode i i ii).1
    obtain ⟨C,ic⟩ := (view.denseIndex i ia).mpr ii
    obtain ⟨p,pa,dp,pc⟩ := point.hit i C ia ic
    exact ⟨A,p,dA,pa,dp,(view.row i p C ia pa ic).mp pc⟩
  · intro i a t k ti tk xa
    obtain ⟨iw,aw⟩ := real.bound_l xa
    obtain ⟨p,pa,dp,name⟩ := point.digitWitness i a xa
    exact ⟨A,p,dA,pa,dp,(view.value p i a t k pa iw aw ti tk).mp name⟩
  · intro p i a t k ti tk dp tag
    have tb := (labels.fn.bound_l tk).1
    obtain ⟨j,jw,b,bw,tj⟩ := (labels.product t).mp tb
    obtain ⟨rfl,rfl⟩ := J.injective ti tj
    exact point.digitSound p i a dp ((view.value p i a t k (point.isCondition p dp).1 jw bw ti tk).mpr tag)

#print axioms gh_larson_atomic_point_of_local_code
end UltimateL.Intro.RankMarker
