import UBStrongCodeRelabelOutput
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

/-- Transport the proposed total strategy via the actual bijection
of every internal finite history. -/
theorem vp_strategy_conjugate {w Q δ f H H' σ' : M.Domain}
    (hw : M.IsOmega w) (fb : M.IsSetBijectionFromTo J f Q δ)
    (Hf : Fseq_space_d J w Q H) (H'f : Fseq_space_d J w δ H')
    (σ'f : M.IsSetFunctionFromTo J σ' H' δ) :
    ∃ g σ,M.IsSetBijectionFromTo J g H H' ∧
      (∀ h h',Rd_entry_d h h' g ↔ M.mem h H ∧ Fseq_recode_d J f h h') ∧
      M.IsSetFunctionFromTo J σ H Q ∧
      ∀ h h' q r,Rd_entry_d h h' g → Rd_entry_d h' r σ' → Rd_entry_d h q σ → Rd_entry_d q r f := by
  obtain ⟨g,gb,gr,_⟩ := ZF.fseq_recode_l J Z hw Hf H'f fb
  obtainₛ (point) σ,σf,sr := ⟪h ∈ H ↦ q ∈ Q | ∃ h' r,
    rd_entry0_sat_l(h,h',g) ∧ rd_entry0_sat_l(h',r,σ') ∧ rd_entry0_sat_l(q,r,f)⟫ using J
  case value =>
    intro h hH
    obtain ⟨h',h'H,hh'⟩ := gb.1.1.2.2 h hH
    obtain ⟨r,rδ,h'r⟩ := σ'f.2.2 h' h'H
    obtain ⟨q,qQ,qr⟩ := fb.2 r rδ
    refine ⟨q,qQ,⟨h',r,hh',h'r,qr⟩,?_⟩
    rintro q' ⟨h'',r',hh'',h''r',q'r'⟩
    have eq := gb.1.1.1.2 h h'' h' hh'' hh'
    subst h''
    have eq := σ'f.1.2 h' r' r h''r' h'r
    subst r'
    exact fb.1.2 q q' r qr q'r'
  refine ⟨g,σ,gb,gr,σf,fun h h' q r hh' h'r hq=>?_⟩
  obtain ⟨_,h'',r',hh'',h''r',qr'⟩ := (sr h q).mp hq
  have eq := gb.1.1.1.2 h h'' h' hh'' hh'
  subst h''
  exact σ'f.1.2 _ r' r h''r' h'r ▸ qr'

/-- Relabel a countable range and all its strategy closure tests.
The image is enumerated by the literal composition, not chosen
from a class of enumerations. -/
theorem vp_relabel_closed_range {w Q δ f H H' g σ σ' P e : M.Domain}
    (hw : M.IsOmega w) (fb : M.IsSetBijectionFromTo J f Q δ)
    (gb : M.IsSetBijectionFromTo J g H H') (Hf : Fseq_space_d J w Q H)
    (gr : ∀ h h',Rd_entry_d h h' g ↔ M.mem h H ∧ Fseq_recode_d J f h h')
    (σf : M.IsSetFunctionFromTo J σ H Q)
    (align : ∀ h h' q r,Rd_entry_d h h' g → Rd_entry_d h' r σ' → Rd_entry_d h q σ → Rd_entry_d q r f)
    (ps : M.MemberSubset P Q) (ef : M.IsSetFunctionFromTo J e w P) (eo : M.IsSetSurjectiveOnto J e w P)
    (cl : ∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ → (∀ t,VpRange h t → M.mem t P) → M.mem q P) :
    ∃ P' e',M.MemberSubset P' δ ∧ M.IsSetFunctionFromTo J e' w P' ∧ M.IsSetSurjectiveOnto J e' w P' ∧
      (∀ q r,Rd_entry_d q r f → (M.mem q P ↔ M.mem r P')) ∧
      (∀ h',M.mem h' H' → ∀ r,Rd_entry_d h' r σ' → (∀ t,VpRange h' t → M.mem t P') → M.mem r P') := by
  have ef' : M.IsSetFunctionFromTo J e w Q := ⟨ef.1,ef.2.1,fun n nw=>by
    obtain ⟨q,qp,nq⟩ := ef.2.2 n nw
    exact ⟨q,ps q qp,nq⟩⟩
  obtain ⟨e',e'f,er⟩ := ZF.fseq_compose_l J Z fb.1.1 ef'
  obtain ⟨P',ct,pl,ps'⟩ := vp_counted_range Z hw e'f
  have ef'' : M.IsSetFunctionFromTo J e' w P' := ⟨e'f.1,e'f.2.1,fun n nw=>by
    obtain ⟨r,_,nr⟩ := e'f.2.2 n nw
    exact ⟨r,(pl r).mpr ⟨n,nr⟩,nr⟩⟩
  have eo' : M.IsSetSurjectiveOnto J e' w P' := by
    intro r rp
    obtain ⟨n,nr⟩ := (pl r).mp rp
    exact ⟨n,e'f.input_mem_of_pairMember nr,nr⟩
  have range q r (qr : Rd_entry_d q r f) : M.mem q P ↔ M.mem r P' := by
    constructor
    · intro qp
      obtain ⟨n,nw,nq⟩ := eo q qp
      exact (pl r).mpr ⟨n,(er.2 n r).mpr ⟨q,nq,qr⟩⟩
    · intro rp
      obtain ⟨n,nr⟩ := (pl r).mp rp
      obtain ⟨q',nq',q'r⟩ := (er.2 n r).mp nr
      exact fb.1.2 q' q r q'r qr ▸ ef.output_mem_of_pairMember nq'
  refine ⟨P',e',ps',ef'',eo',range,fun h' h'H r hr hit=>?_⟩
  obtain ⟨h,hH,hh'⟩ := gb.2 h' h'H
  obtain ⟨q,_,hq⟩ := σf.2.2 h hH
  have qP : M.mem q P := by
    refine cl h hH q hq (fun t tr=>?_)
    obtain ⟨i,it⟩ := tr
    -- t is in the domain of f because the recoded history is a
    -- finite Q-word, so no unbounded representative choice occurs.
    have tQ : M.mem t Q := by
      obtain ⟨n,nw,fn⟩ := (Hf h).mp hH
      exact fn.output_mem_of_pairMember it
    obtain ⟨s,_,ts⟩ := fb.1.1.2.2 t tQ
    have ish := ((gr h h').mp hh').2.2 i s |>.mpr ⟨t,it,ts⟩
    exact (range t s ts).mpr (hit s ⟨i,ish⟩)
  exact (range q r (align h h' q r hh' hr hq)).mp qP

#print axioms vp_strategy_conjugate
#print axioms vp_relabel_closed_range
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
