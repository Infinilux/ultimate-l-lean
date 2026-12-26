import ColumnLCFDActualStrongSource
import ColumnLCFDStrongNormalityGood
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate LCStrongBadSet / lcStrongBadSet_m (D H c g eη e eta S1 Bad) in L using C,W,J,W.1 :=
  ⟪∀i,i∈Bad↔i∈S1∧LCStrongBadPoint(D,H,c,g,eη,e,eta,i)⟫

set_predicate LCStageDifference / lcStageDifference_m (S1 Bad Gstage) in L :=
  ⟪∀i,i∈Gstage↔i∈S1∧i∉Bad⟫

set_predicate LCClockSubset / lcClockSubset_m (κ Clock Gstage Good) in L :=
  ⟪∀a,a∈Good↔a∈κ∧∃i∈Gstage,rd_entry0_sat_l(i,a,Clock)⟫

theorem local_strong_bad_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H c g eη e eta S1:(hb_model_l Z q).Domain}
    (od:∀i:Fin 8,Ob_d p ([D,H,c,g,eη,e,eta,S1].get i).val):
    ∃Bad:(hb_model_l Z q).Domain,LCStrongBadSet (hb_model_zfc_l Z q) D H c g eη e eta S1 Bad∧Ob_d p Bad.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨Bad,read⟩:=strong_bad_exists C D H c g eη e eta S1
  have bad:LCStrongBadSet C D H c g eη e eta S1 Bad:=read
  let ψ:UnarySchema 8:=⟨closedₛ lcStrongBadSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let env:Env L 8:=⟨fun i=>[D,H,c,g,eη,e,eta,S1].get i,fun _=>D⟩
  refine ⟨Bad,bad,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od Bad
  intro B'
  have sat:ψ.denote env B'↔LCStrongBadSet C D H c g eη e eta S1 B':=by
    simp only [ψ,schema_eval,lcStrongBadSet_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (bad i).symm,fun eq=>eq.symm ▸ bad⟩

/-- Both sets in the first disjointness subclaim are OD from the
same one-good position. The new actual Good subset is not a chosen
real-code approximation. -/
theorem local_strong_good_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {S1 Bad Gstage κ Clock Good:(hb_model_l Z q).Domain}
    (so1:Ob_d p S1.val) (bo:Ob_d p Bad.val) (ko:Ob_d p κ.val) (co:Ob_d p Clock.val)
    (gr:LCStageDifference (L:=hb_model_l Z q) S1 Bad Gstage)
    (read:LCClockSubset (L:=hb_model_l Z q) κ Clock Gstage Good):
    Ob_d p Gstage.val∧Ob_d p Good.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let φ:UnarySchema 2:=⟨closedₛ lcStageDifference_m (.bound 1) (.bound 2) .newest⟩
  let ρ:Env L 2:=⟨fun i=>[S1,Bad].get i,fun _=>S1⟩
  have go:Ob_d p Gstage.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ (Fin.cases so1 (Fin.cases bo (fun i=>i.elim0))) Gstage
    intro G'
    have sat:φ.denote ρ G'↔LCStageDifference (L:=L) S1 Bad G':=by
      simp only [φ,schema_eval,lcStageDifference_sat_l];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (gr i).symm,fun eq=>eq.symm ▸ gr⟩
  let ψ:UnarySchema 3:=⟨closedₛ lcClockSubset_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let env:Env L 3:=⟨fun i=>[κ,Clock,Gstage].get i,fun _=>κ⟩
  refine ⟨go,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env
    (Fin.cases ko (Fin.cases co (Fin.cases go (fun i=>i.elim0)))) Good
  intro E
  have sat:ψ.denote env E↔LCClockSubset (L:=L) κ Clock Gstage E:=by
    simp only [ψ,schema_eval,lcClockSubset_sat_l W.1];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (read i).symm,fun eq=>eq.symm ▸ read⟩

#print axioms local_strong_bad_od
#print axioms local_strong_good_od
end UltimateL.RouteCol.LCFD
