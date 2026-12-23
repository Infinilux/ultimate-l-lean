import UltimateL_WoodinGHClubPatterns
import UltimateL_WoodinGHPathBound
import UltimateL_WoodinGHOrdinalNameFibers

/-! A countable ordinal has a code with rank labels in any
countable ordinal containing it. Conversely, labels bounding the
decoded edges bound the actual ordinal, by internal foundation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

include Z in
theorem gh_path_ordinal_strict (oa : M.IsOrdinal a) (oc : M.IsOrdinal c)
    (le : M.MemberSubset a b) (bc : M.mem b c) : M.mem a c := by
  rcases KP.ordinal_trichotomy_l K oa oc with eq|lt|gt
  · subst c
    exact (KP.mem_irrefl_d K b (le _ bc)).elim
  · exact lt
  exact (KP.mem_irrefl_d K b (le _ (oa.transitive c gt b bc))).elim

include Z in
set_option maxHeartbeats 1200000 in
theorem gh_path_ordinal_bound (ord : M.IsOrdinal δ) (oq : M.IsOrdinal q)
    (name : Kh_name_d w z f g u q) (rf : Fn0_d w δ r)
    (ranks : GhPathRanks (M:=M) f g u r) : M.mem q δ := by
  obtain ⟨D,Y,E,iso⟩ := name
  obtainₛ H,cut := ⟪a ∈ Y | Formula.satisfies_isOrdinal_iff(a) ∧
    ∃ i v, rd_entry0_sat_l(i,a,E) ∧ rd_entry0_sat_l(i,v,r) ∧ ¬ a ⊆ v⟫
  obtain ⟨v,vd,zv⟩ := rf.2.1 z (iso.1 z (iso.fn_l.bound_l iso.root_l).1)
  refine gh_path_ordinal_strict Z oq ord ?_ vd
  apply Classical.byContradiction
  intro bad
  have qh := (cut q).mpr ⟨(iso.fn_l.bound_l iso.root_l).2,oq,z,v,iso.root_l,zv,bad⟩
  obtain ⟨a,ah,min⟩ := KP.mem_minimal_exists_d K ⟨q,qh⟩
  obtain ⟨_,oa,i,c,ia,ic,no⟩ := (cut a).mp ah
  apply no
  intro b ba
  obtain ⟨j,jw,jb,edge⟩ := iso.child_l ia ba
  obtain ⟨t,_,jt⟩ := rf.2.1 _ jw
  refine gh_path_ordinal_strict Z (oa.mem ba) (ord.mem (rf.bound_l ic).2) ?_ (ranks j i t c jt ic edge)
  exact Classical.byContradiction fun fail => min b
    ((cut b).mpr ⟨(iso.fn_l.bound_l jb).2,oa.mem ba,j,t,jb,jt,fail⟩) ba

include Z hw in
set_option maxHeartbeats 1300000 in
theorem gh_path_ordinal_name (zw : M.mem z w) (idx : Kc_index_d J w f g)
    (ord : M.IsOrdinal δ) (small : M.CardinalLessOrEqual J δ w) (qd : M.mem q δ) :
    ∃ u r, Fn0_d w w u ∧ Kh_name_d w z f g u q ∧ Fn0_d w δ r ∧
      GhPathRanks (M:=M) f g u r := by
  obtain ⟨H,inj⟩ := small
  have cover : Kc_cover_d w δ H q :=
    ⟨ord.transitive,qd,fn0_of_function_l K inj.1,fun i _ j _ a _ h k => inj.2 i j a h k⟩
  obtain ⟨u,D,E,bin,iso⟩ := kc_object_encode_l Z hw zw idx cover
  obtainₛ (point) r,fn,read := ⟪i ∈ w ↦ v ∈ δ | rd_entry0_sat_l(i,v,E) ∨
    (i ∉ D ∧ GhEqual(v,q))⟫ using J
  case value =>
    intro i _
    by_cases hi : M.mem i D
    · obtain ⟨v,vd,iv⟩ := iso.fn_l.2.1 _ hi
      exact ⟨v,vd,.inl iv,fun y h =>
        (fn0_function_l K iso.fn_l).1.2 i v y iv (h.resolve_right (fun a => a.1 hi))⟩
    exact ⟨q,qd,.inr ⟨hi,rfl⟩,fun _ h =>
      (h.resolve_left (fun e => hi (iso.fn_l.bound_l e).1)).2.symm⟩
  refine ⟨u,r,bin.1,⟨D,δ,E,iso⟩,fn0_of_function_l K fn,?_⟩
  intro i j a c ia jc edge
  have lift {k v} (kv : Rd_entry_d k v r) (bit : Kc_bit_d f g u k k) : Rd_entry_d k v E := by
    obtain ⟨kw,h⟩ := (read k v).mp kv
    exact h.resolve_right (fun miss => miss.1 ((iso.2.1 _ kw).mpr bit))
  exact (iso.edge_l (lift ia edge.1) (lift jc edge.2.1)).mp edge

#print axioms gh_path_ordinal_strict
#print axioms gh_path_ordinal_bound
#print axioms gh_path_ordinal_name
end UltimateL.Intro.RankMarker
