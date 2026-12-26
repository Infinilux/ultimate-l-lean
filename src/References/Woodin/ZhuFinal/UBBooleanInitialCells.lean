import UBBooleanOriginalPrune
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem selected_first_hit {κ U E N L R G a δ h x V i q : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (wf : Wf_rel_d U E)
    (prune : ∀ b a, Rd_entry_d b a G ↔ M.mem a U ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z U E N L a b x)
    (au : M.mem a U) (oδ : M.IsOrdinal δ)
    (hr : ∀ i q, Rd_entry_d i q h ↔ M.mem i δ ∧ ChildIndex Z U G a q i)
    (sem : Bsem_d I U E N L x V) (xr : M.mem x R)
    (iq : Rd_entry_d i q h) :
    GhFirstBooleanChild Z U E N L a q x ↔ M.mem q V ∧
       ∀ j, M.mem j i → ∀ t, Rd_entry_d j t h → ¬ M.mem t V := by
  have qi := (hr i q).mp iq
  have qg := (child_index_edge Z qi.2).2
  have qe : Rd_entry_d q a E := by
    obtain ⟨_,_,_,first⟩ := (prune q a).mp qg
    exact first.2.1
  constructor
  · rintro ⟨qu,qe,V',sem',qv,min⟩
    obtain ⟨_,_,uniq⟩ := bsem_exists_unique_l I Z wf N L x
    obtain rfl : V'=V := (uniq V' sem').trans (uniq V sem).symm
    refine ⟨qv,fun j ji t jt tv=>?_⟩
    have tj := (hr j t).mp jt
    obtain ⟨tu,tg⟩ := child_index_edge Z tj.2
    obtain ⟨_,_,_,first⟩ := (prune t a).mp tg
    have tq := (child_index_laws Z oκ uκ tj.2 qi.2).2.mpr ji
    exact min t tq tu first.2.1 tv
  · rintro ⟨qv,first⟩
    refine ⟨(child_index_edge Z qi.2).1,qe,V,sem,qv,fun t tq tu te tv=>?_⟩
    obtainₛ S,sr := ⟪r ∈ U | rd_entry0_sat_l(r,a,E) ∧ r ∈ V⟫
    obtain ⟨b,bs,min⟩ := KP.mem_minimal_exists_d K ⟨t,(sr t).mpr ⟨tu,te,tv⟩⟩
    obtain ⟨bu,be,bv⟩ := (sr b).mp bs
    have firstB : GhFirstBooleanChild Z U E N L a b x :=
      ⟨bu,be,V,sem,bv,fun r rb ru re rv=>min r ((sr r).mpr ⟨ru,re,rv⟩) rb⟩
    have bg := (prune b a).mpr ⟨au,x,xr,firstB⟩
    have bq : M.mem b q := by
      rcases oκ.compare_eq_l Z.1 (uκ b bu) (uκ t tu) with eq|bt|tb
      · exact eq.symm ▸ tq
      · exact (oκ.mem (uκ q (child_index_edge Z qi.2).1)).transitive t tq b bt
      · exact (min t ((sr t).mpr ⟨tu,te,tv⟩) tb).elim
    obtain ⟨j,bj⟩ := child_index_total Z oκ uκ bu bg
    have ji := (child_index_laws Z oκ uκ bj qi.2).2.mp bq
    exact first j ji b ((hr j b).mpr ⟨oδ.transitive i qi.1 j ji,bj⟩) bv

/-- A genuine first-hit rank can be computed entirely in the
small copied forest, with the root indices preserved. -/
set_predicate SmallCell / smallCell_m (A B C D h x i) in M using I :=
  ⟪∃ V, Bsem_d(A,B,C,D,x,V) ∧ ∃ q, rd_entry0_sat_l(i,q,h) ∧ q ∈ V ∧
    ∀ j ∈ i, ∀ t, rd_entry0_sat_l(j,t,h) → t ∉ V⟫

include Z in
theorem first_hit_copy {κ U E N L R G a δ h x V μ Q S f A B C D h' i q : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (wf : Wf_rel_d U E)
    (prune : ∀ b a, Rd_entry_d b a G ↔ M.mem a U ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z U E N L a b x)
    (au : M.mem a U) (oδ : M.IsOrdinal δ)
    (hr : ∀ i q, Rd_entry_d i q h ↔ M.mem i δ ∧ ChildIndex Z U G a q i)
    (sem : Bsem_d I U E N L x V) (xr : M.mem x R)
    (transport : Bsem_d I U G N L x V)
    (copy : SmallBooleanCopy Z μ U G N L Q S f A B C D)
    (wf' : Wf_rel_d A B)
    (hmap : ∀ i q, Rd_entry_d i q h → M.mem q S)
    (compose : ∀ i t, Rd_entry_d i t h' ↔ ∃ q, Rd_entry_d i q h ∧ Rd_entry_d q t f)
    (iq : Rd_entry_d i q h) :
    GhFirstBooleanChild Z U E N L a q x ↔ SmallCell Z A B C D h' x i := by
  obtain ⟨W,sw,rel⟩ := small_boolean_copy_truth Z copy transport
  obtain ⟨t,_,qt⟩ := copy.code.1.2.2 q (hmap i q iq)
  have it := (compose i t).mpr ⟨q,iq,qt⟩
  have hrfn : ∀ i q r, Rd_entry_d i q h → Rd_entry_d i r h → q=r := fun i q r iq ir =>
    (child_index_laws Z oκ uκ ((hr i q).mp iq).2 ((hr i r).mp ir).2).1.mpr rfl
  refine (selected_first_hit Z oκ uκ wf prune au oδ hr sem xr iq).trans ⟨?_,?_⟩
  · rintro ⟨qv,first⟩
    refine ⟨W,sw,t,it,(rel q t qt).mpr qv,fun j ji v jv vw=>?_⟩
    obtain ⟨r,jr,rv⟩ := (compose j v).mp jv
    exact first j ji r jr ((rel r v rv).mp vw)
  · rintro ⟨W',sw',v,iv,vw,first⟩
    obtain ⟨_,_,unique⟩ := bsem_exists_unique_l I Z wf' C D x
    obtain rfl : W'=W := (unique W' sw').trans (unique W sw).symm
    obtain ⟨r,ir,rv⟩ := (compose i v).mp iv
    obtain rfl := hrfn i q r iq ir
    refine ⟨(rel q v rv).mp vw,fun j ji r jr rv' =>?_⟩
    obtain ⟨s,_,rs⟩ := copy.code.1.2.2 r (hmap j r jr)
    exact first j ji s ((compose j s).mpr ⟨r,jr,rs⟩) ((rel r s rs).mpr rv')

#print axioms selected_first_hit
#print axioms first_hit_copy
end UltimateL.HODSeat.UBScaleSource
