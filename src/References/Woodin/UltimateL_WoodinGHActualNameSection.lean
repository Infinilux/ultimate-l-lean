import UltimateL_WoodinGHNamedSections
import UltimateL_WoodinHCGuardTrack

/-! An actual ordinal-definable tree for the basic HC-name section.
Its alphabet and tree are chosen once, for the specified HOD coding
functions, before either the query predicate or its fixed parameters
are chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 500000 in
/-- The valid names really are exactly the real codes with a decoded
object. The OD tree uses the given HOD index, not a new convention. -/
theorem gh_actual_name_tree {w z f g : H.Domain} {R : M.Domain}
    (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g) :
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔
        M.mem b R ∧ ∃ x, Kh_counted_d w.val x ∧ Kh_name_d w.val z.val f.val g.val b x := by
  let e := ghHodIncl Z
  have empty : ∀ a, ¬ M.mem a z.val := fun a h =>
    ((e.full z a).mp h).elim (fun u hu => hz u hu.1)
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have up := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hu
  have uw : u = w := Subtype.ext (up.eq_l Z.1 real.1)
  have hw : H.IsOmega w := uw ▸ hu
  have idx' := idx.image_l W Z e.map e.inj e.full hw
  have re (b) : M.mem b R ↔ Fn0_d w.val w.val b :=
    (real.2 b).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  obtain ⟨Ω,oh⟩ := ZF.exists_hartogsNumber Z J w.val
  obtain ⟨κ,P,G,T,ord,prod,space,tree,od,proj⟩ :=
    kc_validity_od_ordinal_projected_tree Z (A := R) real.1 dc oh empty zw re idx'
      (hod_od_l f.property) (hod_od_l g.property)
  refine ⟨κ,P,G,T,ord,prod,space,tree,od,fun b => (proj b).trans ?_⟩
  refine and_congr_right (fun br => ⟨?_,?_⟩)
  · exact kc_valid_name_l Z real.1 dc empty zw re idx' br
  · rintro ⟨x,_,D,U,F,name⟩
    exact name.valid_l Z real.1 empty zw re idx' ((re b).mp br)

/-- On every nonempty named section whose formula is true of all
countable candidates, the same actual OD tree serves as section tree.
In particular no OD or tree hypothesis is needed for the payoff E. -/
theorem gh_actual_name_section {w z f g : H.Domain} {R E : M.Domain}
    (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g) :
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ {n : Nat} (φ : Kh_form_m (n+1)) (v : Fin n → M.Domain),
        (∀ x y, Kh_counted_d w.val x → Kh_counted_d w.val y →
          (Kh_truth_d E (Kh_counted_d w.val) φ (Fin.cases x v) ↔
            Kh_truth_d E (Kh_counted_d w.val) φ (Fin.cases y v))) →
        (∃ b, GhNamedSection w.val z.val f.val g.val R E φ v b) →
        ∀ b, Tp_projection_d J w.val w.val P G T b ↔
          GhNamedSection w.val z.val f.val g.val R E φ v b := by
  obtain ⟨κ,P,G,T,ord,prod,space,tree,od,proj⟩ := gh_actual_name_tree Z real dc hz zw idx
  have counted {b x} (name : Kh_name_d w.val z.val f.val g.val b x) :
      Kh_counted_d w.val x := by
    obtain ⟨D,U,F,h⟩ := name
    exact ⟨U,h.cover_kp_l (ZF.modelsKP Z)⟩
  refine ⟨κ,P,G,T,ord,prod,space,tree,od,?_⟩
  rintro n φ v same ⟨a,_,y,name,pass⟩ b
  refine (proj b).trans (and_congr_right fun _ => ⟨?_,?_⟩)
  · rintro ⟨x,hx,xb⟩
    exact ⟨x,xb,(same y x (counted name) hx).mp pass⟩
  · rintro ⟨x,xb,_⟩
    exact ⟨x,counted xb,xb⟩

/-- One literal instance is the query asking whether the decoded
witness is equal to itself. This is not the full-real projection: a
real must have a valid HC decode in the fixed indexing convention. -/
theorem gh_actual_name_self_equality_tree {w z f g : H.Domain} {R E : M.Domain}
    (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g) :
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔
        GhNamedSection w.val z.val f.val g.val R E (.equal (n := 1) 0 0) Fin.elim0 b := by
  obtain ⟨κ,P,G,T,ord,prod,space,tree,od,proj⟩ := gh_actual_name_tree Z real dc hz zw idx
  exact ⟨κ,P,G,T,ord,prod,space,tree,od,fun b => (proj b).trans
    (and_congr_right fun _ => ⟨fun ⟨x,_,h⟩ => ⟨x,h,rfl⟩,fun ⟨x,h,_⟩ => by
      obtain ⟨D,U,F,c⟩ := h
      exact ⟨x,⟨U,c.cover_kp_l (ZF.modelsKP Z)⟩,D,U,F,c⟩⟩)⟩

#print axioms gh_actual_name_tree
#print axioms gh_actual_name_section
#print axioms gh_actual_name_self_equality_tree
end UltimateL.Intro.RankMarker
