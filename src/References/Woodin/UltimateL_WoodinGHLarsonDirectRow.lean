import UltimateL_WoodinGHLarsonBooleanNormalize
import UltimateL_WoodinGHInfinitaryLocal

/-! The direct payload of GhCompressedBoolean has a distinguished
native node. Its readout agrees with that root without assuming a
second semantic law, and the same row descends wherever its fields do. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

theorem gh_larson_direct_row_root {w δ S T H L F q : M.Domain}
    (row : GhLocalBooleanRow (M:=M) δ S T H L F q) (wd : M.mem w δ) :
    ∃ r, M.mem r T ∧ Rd_entry_d w r q ∧
      ∀ x, GhBooleanRowHit Z T H L F q x w ↔ GhLarsonNodeSat Z T H L F r x := by
  obtain ⟨r,rt,wr⟩ := row.total w wd
  refine ⟨r,rt,wr,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨V,ev,s,sv,ws⟩
    exact ⟨V,ev,row.single w s r ws wr ▸ sv⟩
  · rintro ⟨V,ev,rv⟩
    exact ⟨V,ev,r,rv,wr⟩

theorem gh_larson_direct_boolean_source {w R D δ S T H L F q : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w S) (ord : M.IsOrdinal δ)
    (row : GhLocalBooleanRow (M:=M) δ S T H L F q) (wd : M.mem w δ)
    (read : ∀ x, M.mem x R → (M.mem x D ↔ GhBooleanRowHit Z T H L F q x w)) :
    ∃ κ U E A B p, GhLarsonBooleanSource Z w R D κ S U E A B p := by
  obtain ⟨r,rt,_,law⟩ := gh_larson_direct_row_root Z row wd
  have lab : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S := by
    rintro a s _ ⟨v,vs,vf⟩
    obtain ⟨b,_,t,ts,vt⟩ := row.graph.labels v vf
    obtain ⟨rfl,rfl⟩ := I.injective vs vt
    exact ts
  exact gh_larson_boolean_source_of_diagram Z hw fs ord row.graph.nodes row.graph.wf lab rt
    (fun x xr => (read x xr).trans (law x))

include Z W in
theorem gh_larson_boolean_row_pull {δ S T H L F q : N.Domain}
    (row : GhLocalBooleanRow (M:=M) (e.map δ) (e.map S) (e.map T)
      (e.map H) (e.map L) (e.map F) (e.map q)) :
    GhLocalBooleanRow (M:=N) δ S T H L F q := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨gh_infinitary_reflect Z W e row.graph,?_,?_,?_⟩
  · intro p pq
    obtain ⟨i,id',v,vt,hp⟩ := row.table _ (e.mem.mpr pq)
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full hp
    exact ⟨a,e.mem.mp id',b,e.mem.mp vt,ab⟩
  · intro i id'
    obtain ⟨u,ut,iu⟩ := row.total _ (e.mem.mpr id')
    obtain ⟨a,at',rfl⟩ := (e.full T u).mp ut
    exact ⟨a,at',(entry i a q).mpr iu⟩
  · intro i u v iu iv
    exact e.inj (row.single _ _ _ ((entry i u q).mp iu) ((entry i v q).mp iv))

#print axioms gh_larson_direct_boolean_source
#print axioms gh_larson_boolean_row_pull
end UltimateL.Intro.RankMarker
