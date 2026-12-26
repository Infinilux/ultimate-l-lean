import UBBooleanContinuousCode
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem small_diagram_fields_down (e : FullMap N M) {w μ Q : N.Domain} {A E C D : M.Domain}
    (hw : N.IsOmega w) (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ)
    (words : Fseq_space_d J w w Q)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (diag : SmallDiagram (e.map μ) (e.map Q) A E C D) :
    ∃ a e' c d : N.Domain, e.map a=A ∧ e.map e'=E ∧ e.map c=C ∧ e.map d=D ∧ Wf_rel_d a e' := by
  obtain ⟨a,ea⟩ := powers A diag.small
  obtain ⟨c,ec⟩ := powers C (fun q qc=>diag.small q (diag.neg q qc))
  obtain ⟨id,idb⟩ := ZF.exists_identityBijection W J μ
  have μle : N.CardinalLessOrEqual J μ μ := ⟨id,idb.1⟩
  have Qle := ZF.fseq_ordinal_bound_l J W hw oμ wμ (ZF.exists_inclusionInjection W J wμ) words
  obtain ⟨e',ee⟩ := bounded_product_down Z W e hw oμ wμ powers μle μle
    (A:=E) (fun p pe=>by
      obtain ⟨u,v,ua,va,uv⟩ := diag.edges p pe
      exact ⟨u,v,diag.small u ua,diag.small v va,uv⟩)
  obtain ⟨d,ed⟩ := bounded_product_down Z W e hw oμ wμ powers μle Qle
    (A:=D) (fun p pd=>by
      obtain ⟨u,t,ua,tq,ut⟩ := diag.labels p pd
      exact ⟨u,t,diag.small u ua,tq,ut⟩)
  exact ⟨a,e',c,d,ea,ee,ec,ed,bool_wf_down Z W e (ea.symm ▸ ee.symm ▸ diag.wf)⟩

include Z W in
theorem response_fields_down (e : FullMap N M) {w μ Q P : N.Domain} {C : M.Domain}
    (hw : N.IsOmega w) (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ)
    (words : Fseq_space_d J w w Q) (pairs : N.IsCartesianProduct J P w w)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (sub : ∀ p, M.mem p C → ∃ s j, M.mem s (e.map Q) ∧ M.mem j (e.map P) ∧ KPair_d M p s j) :
    ∃ c, e.map c=C := by
  have Qsmall := ZF.fseq_ordinal_bound_l J W hw oμ wμ (ZF.exists_inclusionInjection W J wμ) words
  obtain ⟨id,idb⟩ := ZF.exists_identityBijection W J w
  have pw := ZF.countable_product_l J W hw ⟨id,idb.1⟩ ⟨id,idb.1⟩ pairs
  obtain ⟨p,pi⟩ := pw
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection W J wμ
  exact bounded_product_down Z W e hw oμ wμ powers Qsmall (ZF.exists_compositionInjection W J pi fi) sub

include Z W in
theorem small_root_down (e : FullMap N M) {w μ Q R B : N.Domain}
    {A E C D q : M.Domain}
    (hw : N.IsOmega w) (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ)
    (words : Fseq_space_d J w w Q)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (diag : SmallDiagram (e.map μ) (e.map Q) A E C D) (qa : M.mem q A)
    (read : ∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I A E C D x V → (M.mem q V ↔ M.mem x (e.map B))) :
    ∃ a e' c d r : N.Domain, Wf_rel_d a e' ∧ N.mem r a ∧
      ∀ x, N.mem x R → ∀ V, Bsem_d J a e' c d x V → (N.mem r V ↔ N.mem x B) := by
  obtain ⟨a,e',c,d,ea,ee,ec,ed,wf⟩ := small_diagram_fields_down Z W e hw oμ wμ words powers diag
  obtain ⟨r,ra,er⟩ := (e.full a q).mp (ea.symm ▸ qa)
  refine ⟨a,e',c,d,r,wf,ra,fun x xr V sv=>?_⟩
  have image := bool_sem_image Z W e sv
  exact e.mem.symm.trans ((er ▸ read (e.map x) (e.mem.mpr xr) (e.map V)
    (ea ▸ ee ▸ ec ▸ ed ▸ image)).trans e.mem)
#print axioms small_diagram_fields_down
#print axioms response_fields_down
#print axioms small_root_down
end UltimateL.HODSeat.UBScaleSource
