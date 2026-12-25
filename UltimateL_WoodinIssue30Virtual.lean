import UltimateL_WoodinIssue30CaptureLabel
/-!
# Issue 30: a first-order reading of a label after collapsing its index

A virtual label is an old real whose entire graph consists exactly
of the possible digits at the same ordinal in the finite-word collapse.
The condition and its check names are quantified internally.
No representative, chosen generic or outside model is a parameter.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Virtual / issue30Virtual_m (w S h ξ z) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(z,w,w) ∧
    ∃ δ P R, Formula.satisfies_isSuccessor_iff(δ,ξ) ∧ Fseq_space_d(w,δ,P) ∧
      cond_order_sat_l(P,R,P) ∧
      (∀ p q, entry_sat_l(p,q,R) ↔ p ∈ P ∧ q ∈ P ∧ q ⊆ p) ∧
      (∀ d i, entry_sat_l(d,i,z) ↔ Issue30CanDigit(P,R,w,S,h,ξ,d,i))⟫

set_predicate Issue30VirtualMarked / issue30VirtualMarked_m (S H ξ z) in M using Z, I, Z.1 :=
  ⟪∃ w L h, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Path(w,L,H,h) ∧ Issue30Virtual(w,S,h,ξ,z)⟫

noncomputable def issue30VirtualSchema : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30VirtualMarked_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (issue30VirtualMarked_m_freeClosed _ _ _ _ rfl rfl rfl rfl)⟩

theorem issue30_virtual_denote {w L H h : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k) (S ξ z : M.Domain) :
    Issue30Label issue30VirtualSchema S H ξ z ↔ Issue30Virtual Z w S h ξ z := by
  simp only [Issue30Label,issue30VirtualSchema,schema_eval,issue30VirtualMarked_sat_l Z]
  change Issue30VirtualMarked Z S H ξ z ↔ _
  constructor
  · rintro ⟨v,T,k,hv,fs,pk,hit⟩
    obtain rfl := hw.eq_l Z.1 hv
    obtain rfl := Z.1.eq_of_same_members L T (fun t => (space t).trans (fs t).symm)
    obtain rfl := only k pk
    exact hit
  · intro hit
    exact ⟨w,L,h,hw,space,path,hit⟩

theorem issue30_virtual_iff_of_digits {w S h ξ z : M.Domain} (hw : M.IsOmega w)
    (ox : M.IsOrdinal ξ) (fz : Structure.IsSetFunctionFromTo I z w w)
    (digits : ∀ δ P R, M.SuccessorOf δ ξ → Fseq_space_d I w δ P →
      Cond_order_d M P R P →
      (∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p) →
      ∀ d i, Issue30CanDigit (M:=M) P R w S h ξ d i ↔ Entry_d M d i z) :
    ∀ r, Issue30Virtual Z w S h ξ r ↔ r = z := by
  intro r
  constructor
  · rintro ⟨fr,δ,P,R,su,sp,ord,read,graph⟩
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fr.1.1 fz.1.1
    exact fun d i => (graph d i).trans (digits δ P R su sp ord read d i)
  · rintro rfl
    obtain ⟨δ,_,su⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ox
    obtain ⟨P,R,sp,ord,read⟩ := fseq_collapse_order_l Z hw δ
    exact ⟨fz,δ,P,R,su,sp,ord,read,fun d i => (digits δ P R su sp ord read d i).symm⟩

#print axioms issue30_virtual_denote
#print axioms issue30_virtual_iff_of_digits
end UltimateL.Intro.WeakCollapse
