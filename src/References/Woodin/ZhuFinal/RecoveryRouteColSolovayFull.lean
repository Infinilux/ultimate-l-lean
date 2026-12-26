import RecoveryRouteColSolovayNames
import YesMetaZFC.Model.Forcing.Stage.Extension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)

include Z in
theorem actual_mutually_generic_subset_descends {P R Q S C L X b c : N.Domain}
    {G H : N.Domain → Prop}
    (po : Cond_order_d N P R P) (qo : Cond_order_d N Q S Q)
    (prod : Prod_d W P R Q S C L)
    (gg : Generic_d N P R P G) (hh : Generic_d N Q S Q H)
    (pairgen : Generic_d N C L C (fun s=>∃ p q,G p ∧ H q ∧ KPair_d N s p q))
    (hb : N.mem b P) (hc : N.mem c Q)
    (j : FullMap N M)
    (e : FullMap (extension_l N W P R P G) M)
    (h : FullMap (extension_l N W Q S Q H) M)
    (align : ∀ a s y, Check_d N b a s → Qval_d N P R P G s y → e.map y=j.map a)
    (align' : ∀ a s y, Check_d N c a s → Qval_d N Q S Q H s y → h.map y=j.map a)
    {u : (extension_l N W P R P G).Domain} {v : (extension_l N W Q S Q H).Domain}
    (same : e.map u=h.map v) (sub : M.MemberSubset (e.map u) (j.map X)) :
    ∃ B,j.map B=e.map u := by
  obtain ⟨t,tn,tu⟩ := value_name_l u
  obtain ⟨r,rn,rv⟩ := value_name_l v
  have left a : NameGroundTrace P R b t G a ↔ M.mem (j.map a) (e.map u) := by
    obtain ⟨s,sc,sn,_⟩ := zf_check_l N W hb a
    obtain ⟨y,sy⟩ := name_value_l (R:=R) (z:=P) (U:=G) sn
    exact (name_ground_trace_quot W po gg sc sy tu).trans (by
      rw [←align a s y sc sy]; exact e.mem.symm)
  have right a : NameGroundTrace Q S c r H a ↔ M.mem (j.map a) (h.map v) := by
    obtain ⟨s,sc,sn,_⟩ := zf_check_l N W hc a
    obtain ⟨y,sy⟩ := name_value_l (R:=S) (z:=Q) (U:=H) sn
    exact (name_ground_trace_quot W qo hh sc sy rv).trans (by
      rw [←align' a s y sc sy]; exact h.mem.symm)
  obtain ⟨B,br⟩ := actual_product_name_trace_intersection W po qo prod gg hh pairgen hb hc
    (fun a _=> (left a).trans (same.symm ▸ (right a).symm))
  refine ⟨B,Z.1.eq_of_same_members _ _ (fun a=>⟨?_,?_⟩)⟩
  · intro ab
    obtain ⟨w,wb,rfl⟩ := (j.full B a).mp ab
    exact (left w).mp ((br w).mp wb).2
  · intro au
    obtain ⟨w,wx,rfl⟩ := (j.full X a).mp (sub a au)
    exact j.mem.mpr ((br w).mpr ⟨wx,(left w).mpr au⟩)
#print axioms actual_mutually_generic_subset_descends
end UltimateL.RouteCol
