import UltimateL_WoodinWeakQueryTrees
import YesMetaZFC.Model.SetTheory.Reflection.SkolemFinitary

/-!
# Issue 30: true forced coverage of the two rooted trees for one probe

The finite certificate uses the coordinate layout of YesMetaZFC's
CountableSharpTreeCoverageSyntax. Unlike that application's sharp
formula and empty name, we allow an arbitrary free-closed formula and
an actual source name σ. Only local structure data are reflected.
All branch construction is inside the *same* canonical generic;
the old soundness theorem is separate.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}}

set_predicate Issue30SourceName / issue30SourceName_m (X P σ) in M :=
  ⟪lr_rel_anchor_sat_l[⟨(name_m (.bound 0) (.bound 1) : Formula 1 2), name_m_freeClosed _ _ rfl rfl⟩]
      (X, rowₛ[P,σ])⟫

theorem issue30_source_name_iff (I : kpair_convention_l.Interpretation M)
    {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ext : Extensional (smdl_structure_l I (R:=R) src.1.2.1))
    (P σ : (smdl_structure_l I (R:=R) src.1.2.1).Domain) :
    Issue30SourceName X P.val σ.val ↔ Name_d (smdl_structure_l I (R:=R) src.1.2.1) P σ := by
  let N := smdl_structure_l I (R:=R) src.1.2.1
  let η : Env N 2 := ⟨fun i => [P,σ].get i,fun _ => P⟩
  let ρ : Env M 3 := ⟨fun i => [X,P.val,σ.val].get i,fun _ => X⟩
  exact (issue30SourceName_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((lr_rel_decode_l I src.1 src.2 tr (name_m (.bound 0) (.bound 1) : Formula 1 2)
      (name_m_freeClosed _ _ rfl rfl) η ρ (.bound 0)
      (Surface.sp_cons (.bound 1) (Surface.sp_cons (.bound 2) (Surface.sp_nil_m 3)))
      rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))).trans
      (name_sat_l N ext η (.bound 0) (.bound 1)))

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

attribute [local simp] Formula.isRegularCardinal in
set_predicate Issue30Base / issue30Base_m (a:62) bound in M
    using Z, Z.1, I satisfies issue30Base_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(a[0]) ∧ Smem_d(a[1] ,a[2] ,a[3]) ∧ Formula.satisfies_isTransitive_iff(a[2]) ∧
    zc_model_sat_l(a[0] ,a[1] ,a[2] ,a[3]) ∧ a[0] ∈ a[2] ∧ a[9] ∈ a[2] ∧ Issue30SourceName(a[2] ,a[6] ,a[8]) ∧ a[8] ∈ a[2] ∧
    a[0] ∈ a[4] ∧ Formula.satisfies_isRegularCardinal_iff(a[4]) ∧ H_d(a[4] ,a[5]) ∧ a[5] ⊆ a[2] ∧ a[6] ∈ a[5] ∧ a[7] ∈ a[5] ∧
    cond_order_sat_l(a[6] ,a[7] ,a[6]) ∧ (∃ p ∈ a[6] , ¬ esp_eq(p,a[6])) ∧
    sh_tree_sat_l(a[0] ,a[1] ,a[2] ,a[3] ,a[10] ,a[11] ,a[12] ,a[13] ,a[14] ,a[15] ,a[16] ,a[17] ,a[18] ,a[19] ,a[20] ,a[21] ,a[22] ,a[23]) ∧
    gn_tree_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[24] ,a[25] ,a[26] ,a[27] ,a[28] ,a[29] ,a[30] ,a[31]) ∧
    jt_tree_sat_l(a[0] ,a[2] ,a[6] ,a[32] ,a[19] ,a[25] ,a[24] ,a[22] ,a[23] ,a[30] ,a[31] ,a[20] ,a[26] ,a[27] ,a[28] ,
      a[33] ,a[34] ,a[35] ,a[36] ,a[37] ,a[38] ,a[39] ,a[40] ,a[41] ,a[42] ,a[43]) ∧
    nr_tree_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[35] ,a[42] ,a[43] ,a[44] ,a[45] ,a[46] ,a[47] ,a[48] ,
      a[49] ,a[50] ,a[51] ,a[52] ,a[53] ,a[54] ,a[55] ,a[56] ,a[57] ,a[58] ,a[59]) ∧
    jt_projection_sat_l(a[36] ,a[38] ,a[39] ,a[20] ,a[27] ,a[28] ,a[44] ,a[45]) ∧ jt_params_sat_l(a[0] ,a[2] ,a[6] ,a[7] ,a[32])⟫

attribute [local simp] cr_force_cover_fields_m_freeClosed cr_tree_total_fields_m_freeClosed in
set_predicate Issue30Both / issue30Both_m (a:62) bound in M
    using Z, Z.1, I satisfies issue30Both_sat_l :=
  ⟪cr_tree_total_shape_l(rowₛ[a[0] ,a[55] ,a[58] ,a[60] ,a[61]]) ∧
    cr_force_cover_sat_l(a[6] ,a[7] ,a[0] ,a[55] ,a[58] ,a[60] ,a[61])⟫
end

noncomputable def issue30Root (φ : Formula 1 4) (n : Fin 62) : Formula 1 62 :=
  qs_tree_m φ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) 
    (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) 
    (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound n)

theorem issue30Root_closed {φ : Formula 1 4} (hc : φ.FreeClosed) (n : Fin 62) :
    (issue30Root φ n).FreeClosed := by
  simp -implicitDefEqProofs [issue30Root,hc]

noncomputable def issue30Input (φ : Formula 1 4) : Formula 1 62 :=
  .conj issue30Base_m (.conj (issue30Root φ 60) (issue30Root (.neg φ) 61))

theorem issue30Input_closed {φ : Formula 1 4} (hc : φ.FreeClosed) :
    (issue30Input φ).FreeClosed :=
  ⟨issue30Base_m_freeClosed,issue30Root_closed hc _,issue30Root_closed (φ:=.neg φ) hc _⟩

theorem issue30Root_sat (Z : M.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed)
    (ρ : Env M 62) (n : Fin 62) (base : Nr_tree_d Z 
    (ρ.bound 0) (ρ.bound 2) (ρ.bound 6) (ρ.bound 7) (ρ.bound 35) (ρ.bound 42) 
    (ρ.bound 43) (ρ.bound 44) (ρ.bound 45) (ρ.bound 46) (ρ.bound 47) (ρ.bound 48) 
    (ρ.bound 49) (ρ.bound 50) (ρ.bound 51) (ρ.bound 52) (ρ.bound 53) (ρ.bound 54) 
    (ρ.bound 55) (ρ.bound 56) (ρ.bound 57) (ρ.bound 58) (ρ.bound 59)) :
    Formula.satisfies ρ (issue30Root φ n) ↔ Qs_tree_d Z φ base
      (ρ.bound 8) (ρ.bound 9) (ρ.bound n) :=
  qs_tree_sat_l Z hc ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) 
    (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) 
    (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound n) base

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 2600000 in
private theorem issue30_cover_in_countable {φ : Formula 1 4} (hc : φ.FreeClosed)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (ρ : Env M 62) (h : Formula.satisfies ρ (issue30Input φ)) : Issue30Both Z ρ.bound := by
  obtain ⟨raw,roots⟩ := (Formula.satisfies_conj_iff ..).mp h
  obtain ⟨root,opp⟩ := (Formula.satisfies_conj_iff ..).mp roots
  obtain ⟨hw,src,tr,cert,hwX,ha,rel,hs,above,reg,hered,sub,pV,qV,O,⟨b,hb,_⟩,
    sh,gn,joint,base,proj,params⟩ := (issue30Base_sat_l Z ρ).mp raw
  let link : Nr_link_d Z joint (ρ.bound 7) (ρ.bound 44) (ρ.bound 45) (ρ.bound 46)
      (ρ.bound 47) (ρ.bound 48) (ρ.bound 49) (ρ.bound 50) (ρ.bound 51) (ρ.bound 52)
      (ρ.bound 53) (ρ.bound 54) (ρ.bound 55) (ρ.bound 56) (ρ.bound 57) (ρ.bound 58)
      (ρ.bound 59) := ⟨base,proj⟩
  let N := smdl_structure_l I (R:=ρ.bound 3) src.1.2.1
  let W := ZFC.models_zf_l (cert.native_l I Z hw)
  let w : N.Domain := ⟨ρ.bound 0,hwX⟩
  let a : N.Domain := ⟨ρ.bound 9,ha⟩
  let σ : N.Domain := ⟨ρ.bound 8,hs⟩
  let p : N.Domain := ⟨ρ.bound 6,sub _ pV⟩
  let q : N.Domain := ⟨ρ.bound 7,sub _ qV⟩
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N p q p :=
    image_cond_order_reflect_l (ZF.modelsKP W) Z.1 Subtype.val ni nf O
  have name := (issue30_source_name_iff I src tr W.1 p σ).mp rel
  have pos := (issue30Root_sat Z hc ρ 60 base).mp root
  have neg := (issue30Root_sat Z (φ:=.neg φ) hc ρ 61 base).mp opp
  let B := ρ.bound 6
  let D := ρ.bound 7
  let args : Fin 5 → M.Domain := fun i => [ρ.bound 0,ρ.bound 55,ρ.bound 58,ρ.bound 60,ρ.bound 61].get i
  have forced : Cr_force_cover_d (M:=M) B D (ρ.bound 0) (ρ.bound 55)
      (ρ.bound 58) (ρ.bound 60) (ρ.bound 61) := by
    intro d hd _
    obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i =>
      (zf_check_l M Z hd (args i)).imp fun _ hc' => hc'.1)
    have names i : Name_d M B (τ i) := check_name_l M (check_range_l M Z) hd (check i)
    refine ⟨τ,check,forces_countable C O count cr_tree_total_m cr_tree_total_m_freeClosed τ names hd ?_⟩
    intro G g gd ξ value
    obtain ⟨j,ground,tot⟩ := signed_extension_cover C src tr w p q σ a hw cert reg above
      hered sub pV O₀ name sh gn joint link params hc pos neg g
    have eq i : ξ.bound i = j.map (args i) :=
      (show Gval_d M B D B G (args i) (ξ.bound i) from ⟨d,τ i,gd,check i,value i⟩).unique_l
        O Z g (ground _)
    have same : ξ.bound = fun i => [j.map (ρ.bound 0),j.map (ρ.bound 55),j.map (ρ.bound 58),
        j.map (ρ.bound 60),j.map (ρ.bound 61)].get i :=
      funext (Fin.cases (eq 0) (Fin.cases (eq 1) (Fin.cases (eq 2)
        (Fin.cases (eq 3) (Fin.cases (eq 4) (fun i => i.elim0))))))
    exact (cr_tree_total_sat_l (preserves_zf_l O Z g) ξ).mpr (same.symm ▸ tot)
  exact ⟨fun _ fx => FMW.old_cover Z C count O ⟨b,hb⟩ hw base.letters.product
    base.sequences pos.1 neg.1 forced fx,forced⟩

/-- The original two trees cover the ground and force coverage on all
new reals of the specified probe. No correctness assumption is needed
for this direction, and no externally countable model is an input. -/
theorem issue30_probe_total {φ : Formula 1 4} (hc : φ.FreeClosed)
    (ρ : Env M 62) (h : Formula.satisfies ρ (issue30Input φ)) : Issue30Both Z ρ.bound := by
  apply (issue30Both_sat_l Z ρ).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZFC)
    (issue30Input φ) issue30Both_m (issue30Input_closed hc) issue30Both_m_freeClosed _ C ρ h
  intro N CN enum onto η data
  exact (issue30Both_sat_l (ZFC.models_zf_l CN) η).mpr
    (issue30_cover_in_countable CN hc ⟨enum,onto⟩ η data)

#print axioms issue30_source_name_iff
#print axioms issue30_probe_total
end UltimateL.Intro.WeakCollapse
