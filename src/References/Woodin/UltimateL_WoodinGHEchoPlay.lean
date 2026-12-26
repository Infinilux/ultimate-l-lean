import UltimateL_WoodinGHEchoImage

/-! The two-round conclusion in the language of the ambient model,
using the library map rather than a restricted class of formulas. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

variable (pat : BinarySchema 1)
set_option maxHeartbeats 5200000 in
set_predicate GhEchoReply / ghEchoReply_m (H w q y a B r b) in M using pat, Z, Z.1 :=
  ⟪∃ C ∈ H, ∃ s, ∃ f ∈ H, Formula.satisfies_isTransitive_iff(C) ∧ B ∈ C ∧ b ∈ C ∧
    Formula.satisfies_isOrdinal_iff(s) ∧ (q ∈ H → s = r) ∧
    (q ∉ H → r ∈ s ∧ ∀ z ∈ b, Formula.satisfies_isOrdinal_iff(z) → z ∈ s) ∧
    GhEchoElem(w,B,C,f) ∧ rd_entry0_sat_l(r,s,f) ∧ rd_entry0_sat_l(y,y,f) ∧
    rd_entry0_sat_l(w,w,f) ∧ rd_entry0_sat_l(a,a,f) ∧ (∀ z ∈ a, rd_entry0_sat_l(z,z,f)) ∧
    GhRichPoint(C,s,y)⟫

set_option maxHeartbeats 4000000 in
set_predicate GhEchoPlay / ghEchoPlay_m (H w q y) in M using pat, Z, Z.1 :=
  ⟪∀ a ∈ H, ∃ B ∈ H, ∃ r, Formula.satisfies_isTransitive_iff(B) ∧
    a ∈ B ∧ w ∈ B ∧ Formula.satisfies_isOrdinal_iff(r) ∧ r ⊆ q ∧
    (q ∈ H → r = q) ∧ (∀ z ∈ a, z ∈ r ↔ z ∈ q) ∧ GhRichPoint(B,r,y) ∧
    ∀ b ∈ H, GhEchoReply (H,w,q,y,a,B,r,b)⟫

include hw cl in
set_option maxHeartbeats 2600000 in
theorem gh_echo_play (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z) (oq : M.IsOrdinal q)
    (param : GhRichParam (M:=M) fixed w q c) (trial : GhEchoTrial Z φ fixed w y c) :
    GhEchoPlay Z (ghRichAt φ cl) H w q y := by
  intro a ah
  obtain ⟨B,r,bh,⟨tb,ab,wb,ord,mark,hit⟩,more⟩ := trial a ((hc _).mp ah)
  obtain ⟨le,eq,read⟩ := gh_rich_trace Z fixed oq param ord (gh_hc_trans B bh r hit.choose) mark
  have one := (gh_rich_point φ cl tb).mpr hit
  refine ⟨B,(hc _).mpr bh,r,tb,ab,wb,ord,le,(fun h z => by rw [eq ((hc _).mp h)]),read,one,?_⟩
  intro b h
  obtain ⟨C,s,f,ch,fh,step⟩ := more b ((hc _).mp h)
  have second := gh_echo_image Z hw φ cl fixed bh tb ab step hit
  obtain ⟨tc,bc,bb,os,shift,elem,rs,yy,ww,aa,zz⟩ := step
  refine ⟨C,(hc _).mpr ch,s,f,(hc _).mpr fh,tc,bc,bb,os,?_,?_,elem,rs,yy,ww,aa,zz,
    (gh_rich_point φ cl tc).mpr second⟩
  · intro qh
    cases fixed
    · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
      exact (KP.mem_irrefl_d K q (param q ((hc q).mp qh) oq)).elim
    change s = r at shift
    exact fun z => by rw [shift]
  intro nq
  cases fixed
  · exact shift
  change q = c at param
  change r = c at mark
  have e : r = q := mark.trans param.symm
  exact (nq ((hc q).mpr (e ▸ gh_hc_trans B bh r hit.choose))).elim

#print axioms gh_echo_play
end UltimateL.Intro.RankMarker
