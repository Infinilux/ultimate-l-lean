import UltimateL_WoodinGHSectionFilter

/-! Two readings of the original E. A single column on written
assignments can be selected before any reply. A column on values
itself can be selected once the old assignment is known. -/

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

/-- This column is uniform in the original assignment, the write
coordinate, and the reply. Its input names the *written* assignment. -/
theorem gh_section_row (graph : GhSectionGraph Z w R f g E T D)
    (top : GhHoldTable Z T w W P m F cx Sx Hx) (jm : M.mem j m) :
    ∃ c, M.mem c R ∧ ∀ p a, Rd_entry_d p a D →
      (GhSectionBit (M:=M) w f g E p c ↔ Ssat_d J W Sx P F m j a) := by
  obtain ⟨_,_,_,_,_,_,_,ht,_,_,ev⟩ := top
  obtain ⟨L,jl⟩ := (ev.1.2.2 j).mp jm
  obtain ⟨c,cr,cl⟩ := graph.onto L (rd_entry_transitive_l graph.transitive ht jl).2
  exact ⟨c,cr,fun p a pa => (graph.edge p c a L pa cl).trans (ssat_value_l J Z ev jl a).symm⟩

def GhSectionColumn (w R f g E D W P Sx m F z i j c : M.Domain) : Prop :=
  M.mem c R ∧ ∀ p t, Rd_entry_d p t D →
    (GhSectionBit (M:=M) w f g E p c ↔ GhSectionTrue Z W P Sx m F z i j t)

/-- Pull the row back to candidate values, without reassigning
any other input and without using a local truth predicate. -/
theorem gh_section_column (graph : GhSectionGraph Z w R f g E T D)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (zp : M.mem z P) (iw : M.mem i w) (jm : M.mem j m) :
    ∃ c, GhSectionColumn Z w R f g E D W P Sx m F z i j c := by
  obtain ⟨L,lt,law⟩ := gh_section_filter Z graph top zp iw jm
  obtain ⟨c,cr,cl⟩ := graph.onto L lt
  exact ⟨c,cr,fun p t pt => (graph.edge p c t L pt cl).trans (law t)⟩

/-- One extra outgoing graph test makes a probe cell sound for
every representative. The column need not be in the echo image. -/
theorem gh_section_refined_cell (column : GhSectionColumn Z w R f g E D W P Sx m F z i j c)
    (pv : Rd_entry_d p v D) (hit : GhSectionTrue Z W P Sx m F z i j v)
    (rt : Rd_entry_d r t D)
    (agree : GhSectionBit (M:=M) w f g E p c ↔ GhSectionBit (M:=M) w f g E r c) :
    GhSectionTrue Z W P Sx m F z i j t :=
  (column.2 r t rt).mp (agree.mp ((column.2 p v pv).mpr hit))

/-- The incoming bits for *all* probes agree. The one outgoing
bit differs. Both comparisons use the very same names of v and B. -/
theorem gh_section_separation (graph : GhSectionGraph Z w R f g E T D)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (frame : GhCutFrame Z T w q x α W P) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w)
    (column : GhSectionColumn Z w R f g E D W P Sx m F z i j c)
    (hit : GhSectionTrue Z W P Sx m F z i j v)
    (bb : Rd_entry_d u B h) (cell : GhFiniteProbeCell (M:=M) W Q B v) :
    GhFiniteProbeCell (M:=M) W Q B B ∧ v ≠ B ∧
    ∃ p r, M.mem p R ∧ M.mem r R ∧ Rd_entry_d p v D ∧ Rd_entry_d r B D ∧
      (∀ a t, Rd_entry_d a t D → M.mem t Q →
        (GhSectionBit (M:=M) w f g E a p ↔ GhSectionBit (M:=M) w f g E a r)) ∧
      GhSectionBit (M:=M) w f g E p c ∧ ¬ GhSectionBit (M:=M) w f g E r c := by
  have tt := graph.transitive
  obtain ⟨_,_,_,lim,lev⟩ := graph.level
  obtain ⟨ne,other,_⟩ := gh_section_canonical_failure Z tt (plain_jensen_limit_rud Z lim lev)
    inside frame top newNames nh hh step bz zp iw bb cell hit
  obtain ⟨p,pr,pv⟩ := graph.onto v (tt W top.2.1 v hit.1)
  obtain ⟨r,rr,rb⟩ := graph.onto B (tt W top.2.1 B other.1)
  exact ⟨other,ne,p,r,pr,rr,pv,rb,fun _ _ at' tq =>
    gh_section_graph_probes Z graph cell.2 other.2 pv rb at' tq,
    (column.2 p v pv).mpr hit,fun bit =>
      gh_section_image_excluded Z newNames nh hh step bz bb ((column.2 r B rb).mp bit)⟩

#print axioms gh_section_row
#print axioms gh_section_column
#print axioms gh_section_refined_cell
#print axioms gh_section_separation
end UltimateL.Intro.RankMarker
