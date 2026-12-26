import UltimateL_WoodinGHNormPassingDescent

/-! Genuine internal definability of the passing *microstep* candidate.
The whole successor is not required to satisfy the decoder. Actual
internal Separation can therefore minimize the true predecessor index,
without quantifying over external Lean structures or a tower parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

set_predicate GhNormAnchoredPassingCode / ghNormAnchoredPassingCode_m (w e R S γ i r E) in M using Z,K,Z.1 :=
  ⟪KP.ord0_sat_l(γ) ∧ ∃ V W δ T C q L n D G,
    Relative.ja_value_sat_l(S,γ,V) ∧ E∈V ∧ KP.succ0_sat_l(δ,γ) ∧ Relative.ja_value_sat_l(S,δ,W) ∧
    n∈w ∧ GhNormMicroTape(e,n,V,D,G) ∧ rd_entry0_sat_l(i,T,G) ∧
    C∈T ∧ (∀ y, y∈C ↔ y∈V ∧ y⊆R) ∧ (∀ y, y∈C ↔ y∈T ∧ y⊆R) ∧
    KP.ord0_sat_l(q) ∧ GhNormRowFunction(T,L) ∧ GhNormRootMatrix(T,q,L) ∧
    ∀ z∈R, z∈E ↔ GhNormRowCell(T,L,r,z)⟫

include Z in
theorem gh_norm_anchored_passing_code_exact {w e R S γ i r E : M.Domain} (hw : M.IsOmega w)
    (ee : ∀z, ¬M.mem z e) (ss : M.TransitiveSet S) :
    GhNormAnchoredPassingCode Z w e R S γ i r E ↔ ∃ V W T C q L,
      M.mem E V ∧ GhNormPassingMicro Z w R S γ V W i T C q L r E := by
  constructor
  · rintro ⟨oc,V,W,δ,T,C,q,L,n,D,G,hV,ev,step,hW,nw,tape,row,ct,pV,pT,oq,fn,root,read⟩
    have next := ja_successor_l S P₀ oc step hV hW
    have tv := ja_transitive_l S P₀ ss hV
    obtain ⟨A,B,Q,tower⟩ := gh_norm_jensen_micro_tower Z hw tv next
    have it := gh_norm_micro_tape_match Z hw ee nw tower tape row
    have tr := (tower.inside i T it).2
    have hit := (gh_norm_root_matrix_read Z hw tr).mp root
    have lt := hit.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    exact ⟨V,W,T,C,q,L,ev,⟨oc,hV⟩,next,⟨A,B,Q,tower,it⟩,ct,pV,pT,oq,
      (gh_norm_row_function_exact Z tr lt).mp fn,hit,fun z zr=>(read z zr).trans (gh_norm_row_cell_exact tr lt)⟩
  · rintro ⟨V,W,T,C,q,L,ev,m⟩
    obtain ⟨δ,succ⟩ := KP.exists_successor K γ
    obtain ⟨W₀,hW⟩ := ja_value_exists_l S P₀ δ
    obtain rfl := jh_step_unique_l P₀ (ja_successor_l S P₀ m.predecessor.1 succ m.predecessor.2 hW) m.successor
    obtain ⟨A,B,Q,tower,it⟩ := m.micro
    have iw := tower.function.input_mem_of_pairMember it
    obtain ⟨n,sn,nw⟩ := hw.1.2 i iw
    obtain ⟨D,G,_,_,tape,res⟩ := gh_norm_jensen_micro_tape Z hw ee nw m.successor tower
    have row := (res.2 i T).mpr ⟨sn.predecessor_mem,it⟩
    have tr := (tower.inside i T it).2
    have lt := m.positive.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    exact ⟨m.predecessor.1,V,W₀,δ,T,C,q,L,n,D,G,m.predecessor.2,ev,succ,hW,nw,tape,row,
      m.power_in,m.power_base,m.power_micro,m.ordinal,(gh_norm_row_function_exact Z tr lt).mpr m.function,
      (gh_norm_root_matrix_read Z hw tr).mpr m.positive,fun z zr=>(m.row z zr).trans (gh_norm_row_cell_exact tr lt).symm⟩

#print axioms gh_norm_anchored_passing_code_exact
end UltimateL.Intro.RankMarker
