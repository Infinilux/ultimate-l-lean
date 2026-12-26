import UltimateL_WoodinGHRichTest

/-! Read the whole family of challenges as a single first-order
test over HC. No well-foundedness or standardness of the ambient
structure is used. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w H y c R x : M.Domain} (real : Baire_d J w R)
variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)
local_alias "Φ" => Kh_form_m.of_formula_l (ghRichTest φ fixed) (gh_rich_test_closed φ cl fixed)

include real in
set_option maxHeartbeats 2200000 in
theorem gh_rich_read (space : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (yr : M.mem y R) (ch : Kh_counted_d w c) :
    Kh_truth_d R (Kh_counted_d w) Φ (fun i => [y,c].get i) ↔
      GhRich (M:=M) φ fixed w y c := by
  have yh := gh_hc_space_reals Z real space y yr
  let ne : Nonempty {z // M.mem z H} := ⟨⟨y,yh⟩⟩
  let L := rt_model_l H ne
  let u : L.Domain := ⟨y,yh⟩
  let d : L.Domain := ⟨c,(space c).mpr ch⟩
  let η : Env L 2 := ⟨Fin.cases u (fun _ => d),fun _ => d⟩
  have same : (fun i => (η.bound i).val) = (fun i => [y,c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  refine (Iff.of_eq (congrArg (Kh_truth_d R (Kh_counted_d w) Φ) same.symm)).trans ?_
  refine (gh_hc_space_formula Z space ne _ (gh_rich_test_closed φ cl fixed) η).trans ?_
  have read (a B : L.Domain) :
      Formula.satisfies ((η.push a).push B) (ghRichBody φ fixed) ↔
        GhRichReply (M:=M) φ fixed w y c a.val B.val :=
    (rt_model_delta_l (gh_hc_space_transitive space) ne (gh_rich_body_delta φ fixed)
      ((η.push a).push B)).trans (gh_rich_body_read Z φ cl fixed real.1 _)
  simp only [ghRichTest,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff]
  constructor
  · intro h a ah
    obtain ⟨B,ok⟩ := h ⟨a,(space a).mpr ah⟩
    exact ⟨B.val,(space _).mp B.property,(read ⟨a,(space a).mpr ah⟩ B).mp ok⟩
  intro h a
  obtain ⟨B,bh,ok⟩ := h a.val ((space _).mp a.property)
  exact ⟨⟨B,(space _).mpr bh⟩,(read a ⟨B,(space _).mpr bh⟩).mpr ok⟩

include real in
theorem gh_rich_defines (dc : Dc_d J w) (ch : Kh_counted_d w c)
    (get : GhRich (M:=M) φ fixed w x c)
    (unique : ∀ y, M.mem y R → GhRich (M:=M) φ fixed w y c → y = x) :
    GhHcDefines (M:=M) Φ w R c x := by
  obtain ⟨H,space⟩ := gh_hc_exists Z dc real
  intro y yr
  exact (gh_rich_read Z real φ cl fixed space yr ch).trans
    ⟨unique y yr,fun h => h.symm ▸ get⟩

#print axioms gh_rich_read
#print axioms gh_rich_defines
end UltimateL.Intro.RankMarker
