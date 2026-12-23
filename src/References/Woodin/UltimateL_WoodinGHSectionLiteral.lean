import UltimateL_WoodinGHSectionBoundary

/-! Use the literal mark of each Baire input. A single continuous map
reads the true child on all reals, before any probe set is supplied.
Failure of local constancy also holds for the corresponding codes in E. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

theorem gh_section_literal (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (graph : GhSectionGraph Z w R f g E T D)
    (column : GhSectionColumn Z w R f g E D W P Sx m F z i j c) :
    ∃ H, GhColumnMap (M:=M) w R f g c H ∧ ∀ t, M.mem t R → ∀ d, Rd_entry_d t d H →
      (M.mem d E ↔ GhSectionTrue Z W P Sx m F z i j t) := by
  obtain ⟨H,map⟩ := gh_column_map_exists Z real idx column.1
  refine ⟨H,map,fun t tr d td => ?_⟩
  obtain ⟨a,ta,ad⟩ := map.2 t tr d td
  refine Iff.trans ?_ (column.2 a t (graph.literal t a tr ta))
  refine ⟨fun de => ⟨d,ad,de⟩,?_⟩
  rintro ⟨d',ad',de⟩
  exact gh_pair_unique Z idx ta.1 (fn0_of_function_l K ((real.2 c).mp column.1)) ad' ad ▸ de

set_option maxHeartbeats 4000000 in
theorem gh_section_marked_boundary (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E')
    (graph : GhSectionGraph Z w R f g E T D) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (frame : GhCutFrame Z T w q x α W P) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w) (jm : M.mem j m)
    (vr : M.mem v R) (hit : GhSectionTrue Z W P Sx m F z i j v) :
    ∃ c H d, M.mem c R ∧ GhColumnMap (M:=M) w R f g c H ∧
      (∀ t, M.mem t R → ∀ e, Rd_entry_d t e H →
        (M.mem e E ↔ GhSectionTrue Z W P Sx m F z i j t)) ∧
      M.mem d R ∧ Rd_entry_d v d H ∧ M.mem d E ∧
      ∀ Q B, Finite_d J w Q → GhFiniteProbeCell (M:=M) W Q B v → ∀ n, M.mem n w →
        ∃ t e, M.mem t R ∧ Rd_entry_d t t h ∧ GhSectionDigits (M:=M) n v t ∧
          GhFiniteProbeCell (M:=M) W Q B t ∧ M.mem e R ∧ Rd_entry_d t e H ∧
          Initial (M:=M) n d e ∧ ¬ M.mem e E := by
  obtain ⟨_,_,_,lim,lev⟩ := graph.level
  have rt := plain_jensen_limit_rud Z lim lev
  obtain ⟨c,col⟩ := gh_section_column Z graph top zp iw jm
  obtain ⟨H,map,read⟩ := gh_section_literal Z real idx graph col
  obtain ⟨d,dr,vd⟩ := (fn0_function_l K map.1.1).2.2 v vr
  refine ⟨c,H,d,col.1,map,read,dr,vd,(read v vr d vd).mpr hit,?_⟩
  intro Q B fin cell n nw
  obtain ⟨k,kw,near⟩ := prefix_modulus Z real map.1 vr dr vd n nw
  obtain ⟨l,lw,nl,kl⟩ := gh_max_nat Z (real.1.isOrdinal K) nw kw
  obtain ⟨t,tr,_,fix,_,digits,other,miss,_⟩ := gh_section_real_boundary Z real xr tc rc base
    graph.transitive rt inside frame top newNames nh hh step bz zp iw vr hit fin cell l lw
  obtain ⟨e,er,te⟩ := (fn0_function_l K map.1.1).2.2 t tr
  exact ⟨t,e,tr,fix,fun a an => digits a (nl a an),other,er,te,
    near t tr e er te (fun a ak u => (digits a (kl a ak) u).mp),
    fun yes => miss ((read t tr e te).mp yes)⟩

#print axioms gh_section_literal
#print axioms gh_section_marked_boundary
end UltimateL.Intro.RankMarker
