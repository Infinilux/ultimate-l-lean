import ColumnCapsuleGlobalSupply
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpFlattenDigit / vpFlattenDigit_m (w D J g k v) in M using Z.1 satisfies vpFlattenDigit_read_l :=
  ⟪∃i∈w,∃j∈w,∃r∈D,(∃p,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,J))∧rd_entry0_sat_l(i,r,g)∧rd_entry0_sat_l(j,v,r)⟫

/-- The genuine generic enumeration of old Baire reals is represented
by a single actual real, with every original digit recoverable. -/
theorem vp_flatten_family {w D J g : M.Domain} (digits : Npair_d I w J)
    (gf : Fn0_d w D g) (reals : ∀r,M.mem r D→Fn0_d w w r) :
    ∃r,Fn0_d w w r∧∀i j k v h,M.mem i w→M.mem j w→Np_d I J i j k→
      Rd_entry_d i h g→(Rd_entry_d k v r↔Rd_entry_d j v h) := by
  let φ : BinarySchema 4 := ⟨closedₛ vpFlattenDigit_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[w,D,J,g].get i,fun _=>w⟩
  have sat k v : φ.denote ρ k v↔VpFlattenDigit (M:=M) w D J g k v := by
    simp only [φ,ρ,schema_eval,vpFlattenDigit_read_l Z]; rfl
  obtain ⟨r,rf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=w) (target:=w)
    (fun k kw=>by
      obtain ⟨i,j,iw,jw,pair⟩ := np_surj_l I digits kw
      obtain ⟨h,hD,ih⟩ := gf.2.1 i iw
      obtain ⟨v,vw,jv⟩ := (reals h hD).2.1 j jw
      exact ⟨v,(sat k v).mpr ⟨i,iw,j,jw,h,hD,pair,ih,jv⟩⟩)
    (fun k _ v v' hv hv'=>by
      obtain ⟨i,iw,j,jw,h,hD,pair,ih,jv⟩ := (sat k v).mp hv
      obtain ⟨i',iw',j',jw',h',hD',pair',ih',jv'⟩ := (sat k v').mp hv'
      obtain ⟨rfl,rfl⟩ := np_injective_l I digits pair pair'
      have eq := gf.2.2 i iw h hD h' hD' ih ih'
      exact (reals h hD).2.2 j jw v ((reals h hD).bound_l jv).2 v' ((reals h hD).bound_l (eq.symm ▸ jv')).2
        jv (eq.symm ▸ jv'))
    (fun k v _ kv=>by
      obtain ⟨i,iw,j,jw,h,hD,_,_,jv⟩ := (sat k v).mp kv
      exact ((reals h hD).bound_l jv).2)
  refine ⟨r,fn0_of_function_l K rf,?_⟩
  intro i j k v h iw jw pair ih
  constructor
  · intro kv
    obtain ⟨i',iw',j',jw',h',hD',pair',ih',jv'⟩ := (sat k v).mp ((read k v).mp kv).2
    obtain ⟨rfl,rfl⟩ := np_injective_l I digits pair pair'
    exact (gf.2.2 i iw h (gf.bound_l ih).2 h' hD' ih ih').symm ▸ jv'
  · intro jv
    exact (read k v).mpr ⟨(np_type_l I digits pair).2.2,(sat k v).mpr ⟨i,iw,j,jw,h,(gf.bound_l ih).2,pair,ih,jv⟩⟩

set_predicate VpFlatSectionDigit / vpFlatSectionDigit_m (J r i j v) in M using Z.1 satisfies vpFlatSectionDigit_read_l :=
  ⟪∃k,(∃p,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,J))∧rd_entry0_sat_l(k,v,r)⟫
set_predicate VpFlatSection / vpFlatSection_m (w J r i h) in M using Z.1 satisfies vpFlatSection_read_l :=
  ⟪fn0_sat_l(w,w,h)∧∀j∈w,∀v∈w,(rd_entry0_sat_l(j,v,h)↔(∃k,(∃p,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,J))∧rd_entry0_sat_l(k,v,r)))⟫

theorem vp_flat_section_exists {w J r i : M.Domain} (digits : Npair_d I w J)
    (rf : Fn0_d w w r) (iw : M.mem i w) :
    ∃h,VpFlatSection (M:=M) w J r i h := by
  let φ : BinarySchema 3 := ⟨closedₛ vpFlatSectionDigit_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun j=>[J,r,i].get j,fun _=>w⟩
  have sat j v : φ.denote ρ j v↔VpFlatSectionDigit (M:=M) J r i j v := by
    simp only [φ,ρ,schema_eval,vpFlatSectionDigit_read_l Z]; rfl
  obtain ⟨h,hf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=w) (target:=w)
    (fun j jw=>by
      obtain ⟨k,kw,ik⟩ := np_total_l I digits iw jw
      obtain ⟨v,_,kv⟩ := rf.2.1 k kw
      exact ⟨v,(sat j v).mpr ⟨k,ik,kv⟩⟩)
    (fun j jw v u hv hu=>by
      obtain ⟨k,kc,kv⟩ := (sat j v).mp hv
      obtain ⟨l,lc,lu⟩ := (sat j u).mp hu
      have eq := np_unique_l I digits kc lc
      exact rf.2.2 k (rf.bound_l kv).1 v (rf.bound_l kv).2 u (rf.bound_l lu).2 kv (eq.symm ▸ lu))
    (fun j v _jw hv=>by obtain ⟨k,_,kv⟩ := (sat j v).mp hv; exact (rf.bound_l kv).2)
  exact ⟨h,fn0_of_function_l K hf,fun j jw v _=>(read j v).trans
    ⟨fun h=>(sat j v).mp h.2,fun h=>⟨jw,(sat j v).mpr h⟩⟩⟩
include Z in
theorem vp_flat_section_unique {w J r i h h' : M.Domain}
    (one : VpFlatSection (M:=M) w J r i h) (two : VpFlatSection (M:=M) w J r i h') : h=h' := by
  apply one.1.ext_l Z.1 two.1
  intro j jw
  obtain ⟨v,vw,jv⟩ := one.1.2.1 j jw
  exact ⟨v,jv,(two.2 j jw v vw).mpr ((one.2 j jw v vw).mp jv)⟩

/-- Reconstruct the entire actual enumeration from the single real
in any ZF model containing that real and the fixed digit table. -/
theorem vp_flat_family_reconstruct {w J r R : M.Domain} (digits : Npair_d I w J)
    (real : Baire_d I w R) (rf : Fn0_d w w r) :
    ∃g,M.IsSetFunctionFromTo I g w R∧∀i,M.mem i w→∀h,(Rd_entry_d i h g↔VpFlatSection (M:=M) w J r i h) := by
  let φ : BinarySchema 3 := ⟨closedₛ vpFlatSection_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[w,J,r].get i,fun _=>w⟩
  have sat i h : φ.denote ρ i h↔VpFlatSection (M:=M) w J r i h := by
    simp only [φ,ρ,schema_eval,vpFlatSection_read_l Z]; rfl
  obtain ⟨g,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=w) (target:=R)
    (fun i iw=>by obtain ⟨h,hc⟩ := vp_flat_section_exists Z digits rf iw; exact ⟨h,(sat i h).mpr hc⟩)
    (fun i _ h h' a b=>vp_flat_section_unique Z ((sat i h).mp a) ((sat i h').mp b))
    (fun i h _ ih=> (real.2 h).mpr (fn0_function_l K ((sat i h).mp ih).1))
  exact ⟨g,gf,fun i iw h=>(read i h).trans
    ⟨fun h=>(sat i _).mp h.2,fun h=>⟨iw,(sat i _).mpr h⟩⟩⟩

#print axioms vp_flatten_family
#print axioms vp_flat_family_reconstruct
end UltimateL.RouteCol

