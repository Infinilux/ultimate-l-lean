import UltimateL_WoodinNativeCoverDescent
import UltimateL_WoodinRaisedRank
import UltimateL_WoodinProbeBudget

/-! Realize an actual named Wilson pair inside the chosen native
inaccessible rank quotient. Trees need not be checks and the lower
pointset is reconstructed; every local small-poset certificate follows
by descent from the original bounded-stage certificate. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ θ V : M.Domain} (rank : V_d I θ V)
variable (nt : Nonempty {x // M.mem x V}) (C₀ : (rt_model_l V nt).Models ZFC)
local_alias "D" => rt_model_l V nt
local_alias "W" => ZFC.models_zf_l C₀
variable {P U : D.Domain} {G : M.Domain → Prop} (O : Cond_order_d D P U P)
variable (g : Generic_d M P.val U.val P.val G)
local_alias "E" => extension_l M Z P.val U.val P.val G
local_alias "N" => extension_l D W P U P (G ∘ Subtype.val)
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P.val U.val P.val G x (e.map x))


variable (OM : Cond_order_d M P.val U.val P.val)
local_alias "ZE" => preserves_zf_l OM Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include rank O g eg in
/-- If the one chosen probe seed index contains the actual five
names, the native quotient itself contains trees with the exact
ambient names and has the full Wilson bound, not just agreement of
the projections in that quotient. -/
theorem native_rank_named_wilson_pair
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (hw : M.IsOmega w)
    (wθ : M.mem w θ) (dV : M.mem δ V)
    (reg : M.IsRegularCardinal I θ) (sl : M.IsStrongLimitCardinal I θ)
    (card : E.IsCardinal J (e.map δ))
    {R X H Y F T S : E.Domain}
    (pair : GroundPair ZE (e.map w) R X H Y F T S)
    (outside : WilsonCoverBelow J (e.map δ) (e.map w) Y F T S)
    (τ : Fin 5 → M.Domain)
    (names : ∀ n, M.mem (τ n) V ∧ Qval_d M P.val U.val P.val G (τ n) ([H,Y,F,T,S].get n)) :
    let d : D.Domain := ⟨δ,dV⟩
    let w₀ : D.Domain := ⟨w,ZF.v_ordinal_mem_l I Z rank wθ⟩
    ∃ h : Generic_d D P U P (G ∘ Subtype.val), ∃ (l : FullMap D N) (i : FullMap N E),
      (∀ z, Gval_d D P U P (G ∘ Subtype.val) z (l.map z)) ∧
      (∀ z, i.map (l.map z) = e.map z.val) ∧
      ∃ f : Fin 5 → N.Domain, (∀ n, Qval_d D P U P (G ∘ Subtype.val) ⟨τ n,(names n).1⟩ (f n) ∧
        i.map (f n) = [H,Y,F,T,S].get n) ∧
      ∃ R₀ X₀, GroundPair (preserves_zf_l O W h) (l.map w₀) R₀ X₀ (f 0) (f 1) (f 2) (f 3) (f 4) ∧
        (∀ x, Fn0_d (l.map w₀) (l.map w₀) x → (N.mem x X₀ ↔ E.mem (i.map x) X)) ∧
        WilsonCoverBelow (kp_pair_l (ZF.modelsKP (preserves_zf_l O W h))) (l.map d) (l.map w₀)
          (f 1) (f 2) (f 3) (f 4) := by
  intro d w₀
  let emb : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y =>
    ⟨fun h => ⟨⟨y,v_transitive_l I rank _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨h,j,l,i,jg,sq,⟨V₀,ran⟩,up,down,_⟩ :=
    raised_rank_reads_all_real_names C hw wθ reg sl rank nt W O g
  have je z : j.map z = e.map z := (jg z).unique_l OM Z g (eg z)
  have comp z : i.map (l.map z) = e.map z.val := (sq z).trans (je _)
  have read z : Gval_d D P U P (G ∘ Subtype.val) z (l.map z) := by
    obtain ⟨b,hb⟩ := h.inhabited
    obtain ⟨t,check,_⟩ := zf_check_l D W (h.proper b hb).1 z
    have n := check_name_l D (check_range_l D W) (h.proper b hb).1 check
    obtain ⟨a,out⟩ := name_value_l (R:=U) (z:=P) (U:=G ∘ Subtype.val) n
    have v : Gval_d M P.val U.val P.val G z.val (i.map a) :=
      ⟨b.val,t.val,hb,image_check_l emb.map emb.inj emb.full (ZF.modelsKP W) Z.1 check,up _ _ out⟩
    have eq := i.inj ((v.unique_l OM Z g (eg z.val)).trans (comp z).symm)
    exact ⟨b,t,hb,check,eq ▸ out⟩
  have found n := down ⟨τ n,(names n).1⟩ _ (names n).2
  obtain ⟨f,hit⟩ := Classical.axiomOfChoice found
  let CN := preserves_zfc_l O C₀ h
  let WN := ZFC.models_zf_l CN
  have ww : N.IsOmega (l.map w₀) := by
    obtain ⟨a,oa⟩ := ZF.exists_omega WN
    have iw := image_omega_kp_l i.map i.inj i.full WN (ZF.modelsKP ZE) oa
    have eq := i.inj ((iw.eq_l ZE.1 ((comp w₀).symm ▸ pair.1.1)))
    exact eq ▸ oa
  have card' : E.IsCardinal J (i.map (l.map d)) := (comp d).symm ▸ card
  have od := (image_ordinal_kp_iff_l i.map i.inj i.full (ZF.modelsKP WN) (ZF.modelsKP ZE)).mpr card'.1
  obtain ⟨en,onto⟩ := count
  have cnt := extension_countable_l Z (B:=P.val) (R:=U.val) (z:=P.val) (G:=G) en onto
  have old : GroundPair ZE (i.map (l.map w₀)) R X (i.map (f 0))
      (i.map (f 1)) (i.map (f 2)) (i.map (f 3)) (i.map (f 4)) := by
    rw [comp,(hit 0).2,(hit 1).2,(hit 2).2,(hit 3).2,(hit 4).2]; exact pair
  have cover : WilsonCoverBelow J (i.map (l.map d)) (i.map (l.map w₀)) (i.map (f 1))
      (i.map (f 2)) (i.map (f 3)) (i.map (f 4)) := by
    rw [comp,comp,(hit 1).2,(hit 2).2,(hit 3).2,(hit 4).2]; exact outside
  obtain ⟨A₀,X₀,gp,trace,lower⟩ := native_wilson_pair_of_image_fields CN (preserves_zfc_l OM C g)
    i cnt ran od card' ww old cover
  exact ⟨h,l,i,read,comp,f,hit,A₀,X₀,gp,trace,lower⟩

#print axioms native_rank_named_wilson_pair
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
