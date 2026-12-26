import ColumnComparisonCone
import YesMetaZFC.Model.Forcing.Collapse.NameCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (AC : W.Models ZFC) (Z : M.Models ZF)
local_alias "T" => ZFC.models_zf_l AC
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include AC Z in
theorem actual_collapse_generic_envelope (e : FullMap W M)
    {w γ P L : W.Domain} {H : M.Domain}
    (hw : W.IsOmega w) (inh : ∃ a,W.mem a γ)
    (space : Fseq_space_d I w γ P)
    (order : ∀ p q,Rd_entry_d p q L ↔ W.mem p P ∧ W.mem q P ∧ W.MemberSubset q p)
    (O : Cond_order_d W P L P) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P L P (fun p=>M.mem (e.map p) H)) :
    let E := extension_l W T P L P (fun p=>M.mem (e.map p) H)
    ∃ (CE : E.Models ZFC) (b : W.Domain) (k : FullMap W E) (j : FullMap E M) (g : E.Domain),
      M.mem (e.map b) H ∧
      (∀ x,ActualQValue T e P L P H x (j.map x)) ∧
      (∀ a,j.map (k.map a)=e.map a) ∧
      E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) g (k.map w) (k.map γ) ∧
      E.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) g (k.map w) (k.map γ) := by
  let G : W.Domain → Prop := fun p=>M.mem (e.map p) H
  let E := extension_l W T P L P G
  have CE : E.Models ZFC := preserves_zfc_l O AC gen
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨km,checks,kfull,kinj,ord⟩ := check_map_ordinals_l O T gen bg
  let k : FullMap W E := ⟨km,kinj,kfull⟩
  obtain ⟨j,law⟩ := actual_generic_full_map T Z e O hH gen
  have align a : j.map (k.map a)=e.map a := by
    obtain ⟨t,cs,_,_⟩ := zf_check_l W T (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor Z T e O hH gen bg j law cs (checks a t cs)
  obtain ⟨g,gf,go,_⟩ := fseq_generic_surjection_l T hw space order gen O inh bg k.map k.inj k.full checks
  -- both pairing conventions are the unique internal Kuratowski convention.
  exact ⟨CE,b,k,j,g,bg,law,align,gf,go⟩

#print axioms actual_collapse_generic_envelope
end UltimateL.RouteCol
