import UBMaximalCodeStable
import UBPointedGenericVote
import ColumnGenericEnvelope
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.Model.Forcing.Ground.Ordinals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.RouteCol
variable {W M : Structure.{0}} (T : W.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z T in
theorem vp_zf_generic_envelope (e : FullMap W M)
    {P L : W.Domain} {H : M.Domain}
    (O : Cond_order_d W P L P) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P L P (fun p=>M.mem (e.map p) H)) :
    let E := extension_l W T P L P (fun p=>M.mem (e.map p) H)
    E.Models ZF ∧
    ∃ (b : W.Domain) (k : FullMap W E) (j : FullMap E M) (H' : E.Domain),
      M.mem (e.map b) H ∧
      (∀ x,ActualQValue T e P L P H x (j.map x)) ∧
      (∀ a,j.map (k.map a)=e.map a) ∧ j.map H'=H ∧
      (∀ a,W.IsOrdinal a → E.IsOrdinal (k.map a)) ∧
      (∀ x,E.IsOrdinal x → ∃ a,W.IsOrdinal a ∧ k.map a=x) ∧
      (∀ p,M.mem (e.map p) H ↔ E.mem (k.map p) H') := by
  let G : W.Domain → Prop := fun p=>M.mem (e.map p) H
  let E := extension_l W T P L P G
  have CE : E.Models ZF := preserves_zf_l O T gen
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨km,checks,kfull,kinj,ord⟩ := check_map_ordinals_l O T gen bg
  let k : FullMap W E := ⟨km,kinj,kfull⟩
  obtain ⟨j,law⟩ := actual_generic_full_map T Z e O hH gen
  have align a : j.map (k.map a)=e.map a := by
    obtain ⟨t,cs,_,_⟩ := zf_check_l W T (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor Z T e O hH gen bg j law cs (checks a t cs)
  obtain ⟨H',hr,_⟩ := gen.value_set_l T O k.map (fun a=>
    (gval_check_map_l O T gen bg k.map checks a (k.map a)).mpr rfl)
  have he : j.map H'=H := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨v,vh,rfl⟩ := (j.full H' y).mp hy
      obtain ⟨p,pg,rfl⟩ := (hr v).mp vh
      exact align p ▸ pg
    · intro hy
      obtain ⟨p,pP,rfl⟩ := (e.full P y).mp (hH y hy)
      exact align p ▸ j.mem.mpr ((hr (k.map p)).mpr ⟨p,hy,rfl⟩)
  exact ⟨CE,b,k,j,H',bg,law,align,he,fun a oa=>(ord (k.map a)).mpr ⟨a,oa,rfl⟩,
    fun x ox=>(ord x).mp ox,fun p=>⟨fun h=>j.mem.mp (show M.mem (j.map (k.map p)) (j.map H') from (align p).symm ▸ he.symm ▸ h),
      fun h=>by
        have h' : M.mem (j.map (k.map p)) (j.map H') := j.mem.mpr h
        rw [align p,he] at h'
        exact h'⟩⟩

#print axioms vp_zf_generic_envelope
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
