import ColumnVpPayloadBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpPayloadRow / vpPayloadRow_m (A T a U) in M :=
  ⟪∃f t p r,rd_entry0_sat_l(a,f,A)∧(∀x,x∈t↔x∈T∧x∈a)∧
    kpair0_sat_l(p,a,f)∧kpair0_sat_l(r,p,t)∧Tc_d(r,U)⟫
set_predicate VpPayloadTable / vpPayloadTable_m (A T θ P) in M :=
  ⟪(∀q∈P,∃a U,kpair0_sat_l(q,a,U))∧∀a U,rd_entry0_sat_l(a,U,P)↔a∈θ∧VpPayloadRow(A,T,a,U)⟫

theorem vp_payload_row_unique {A T a U V : M.Domain} (af : M.IsSetFunction I A)
    (one : VpPayloadRow (M:=M) A T a U) (two : VpPayloadRow (M:=M) A T a V) : U=V := by
  obtain ⟨f,t,p,r,af',tr,pp,rr,tc⟩ := one
  obtain ⟨g,u,q,s,ag,ur,qq,ss,tc'⟩ := two
  obtain rfl := af.2 a f g af' ag
  obtain rfl := Z.1.eq_of_same_members t u fun x=>(tr x).trans (ur x).symm
  obtain rfl := kpair_unique_l M Z.1 pp qq
  obtain rfl := kpair_unique_l M Z.1 rr ss
  exact tc_unique_l Z.1 tc tc'

include C in
theorem vp_payload_table_unique {A T θ P Q : M.Domain}
    (one : VpPayloadTable (M:=M) A T θ P) (two : VpPayloadTable (M:=M) A T θ Q) : P=Q := by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pp
    obtain ⟨a,U,pair⟩ := one.1 p pp
    obtain ⟨q,qpair,qq⟩ := (two.2 a U).mpr ((one.2 a U).mp ⟨p,pair,pp⟩)
    exact kpair_unique_l M Z.1 qpair pair ▸ qq
  · intro pq
    obtain ⟨a,U,pair⟩ := two.1 p pq
    obtain ⟨q,qpair,qq⟩ := (one.2 a U).mpr ((two.2 a U).mp ⟨p,pair,pq⟩)
    exact kpair_unique_l M Z.1 qpair pair ▸ qq

/-- Genuine indexed payload for the entire norm table and an arbitrary
subset of the top ordinal. Each row contains only its ordinal,
one norm graph and the corresponding initial segment of T. -/
theorem vp_payload_table_exists {w κ θ R A T : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (oθ : M.IsOrdinal θ) (counts : ∀a,M.mem a θ→M.CardinalLessOrEqual I a κ)
    (rsmall : ∃U,Tc_d (M:=M) R U∧M.CardinalLessOrEqual I U κ)
    (af : M.IsSetFunction I A) (ad : M.IsDomainOf I θ A)
    (rows : ∀a f,Rd_entry_d a f A→∀p,M.mem p f→
      ∃y b,M.mem y R∧M.mem b a∧KPair_d M p y b) :
    ∃P V,M.IsSetFunctionFromTo I P θ V∧VpPayloadTable (M:=M) A T θ P∧
      ∀a U,Rd_entry_d a U P→M.TransitiveSet U∧M.CardinalLessOrEqual I U κ := by
  have rowExists (a : M.Domain) (aθ : M.mem a θ) : ∃U,VpPayloadRow (M:=M) A T a U := by
    obtain ⟨f,af'⟩ := (ad a).mp aθ
    obtain ⟨t,tr⟩ := KP.intersection_exists_d K T a
    obtain ⟨p,pp⟩ := I.total a f
    obtain ⟨r,rr⟩ := I.total p t
    obtain ⟨U,tc⟩ := ZF.tc_exists_l I Z r
    exact ⟨U,f,t,p,r,af',tr,pp,rr,tc⟩
  let ρ : Env M 2 := ⟨fun i=>[A,T].get i,fun _=>A⟩
  let φ : BinarySchema 2 := ⟨closedₛ vpPayloadRow_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have sat a U : φ.denote ρ a U↔VpPayloadRow (M:=M) A T a U := by
    simp only [φ,ρ,schema_eval,vpPayloadRow_sat_l Z.1]; rfl
  obtain ⟨V,vr⟩ := ZF.exists_functionalImageOn Z φ ρ θ
    (fun a aθ=>by obtain ⟨U,ur⟩ := rowExists a aθ; exact ⟨U,(sat a U).mpr ur⟩)
    (fun a _ U V one two=>vp_payload_row_unique C af ((sat a U).mp one) ((sat a V).mp two))
  obtain ⟨P,pf,pr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=θ) (target:=V)
    (fun a aθ=>by obtain ⟨U,ur⟩ := rowExists a aθ; exact ⟨U,(sat a U).mpr ur⟩)
    (fun a _ U V one two=>vp_payload_row_unique C af ((sat a U).mp one) ((sat a V).mp two))
    (fun a U aθ h=>(vr U).mpr ⟨a,aθ,h⟩)
  have tab : VpPayloadTable (M:=M) A T θ P := ⟨pf.1.1,fun a U=>(pr a U).trans (and_congr_right fun _=>sat a U)⟩
  refine ⟨P,V,pf,tab,?_⟩
  intro a U edge
  have aθ := pf.input_mem_of_pairMember edge
  have ac := counts a aθ
  obtain ⟨f,t,p,r,af',tr,pp,rr,tc⟩ := ((tab.2 a U).mp edge).2
  have asmall := vp_tc_ordinal_bound C hw inf (oθ.mem aθ) ac
  have fsmall := vp_tc_relation_bound C hw inf rsmall asmall (rows a f af')
  have tsmall := vp_tc_subset_ordinal_bound C hw inf (oθ.mem aθ) ac (fun x xt=>((tr x).mp xt).2)
  have psmall := vp_tc_pair_bound C hw inf asmall fsmall pp
  obtain ⟨U',tc',uc⟩ := vp_tc_pair_bound C hw inf psmall tsmall rr
  exact ⟨tc.1,tc_unique_l Z.1 tc' tc ▸ uc⟩

#print axioms vp_payload_table_exists
end UltimateL.RouteCol

