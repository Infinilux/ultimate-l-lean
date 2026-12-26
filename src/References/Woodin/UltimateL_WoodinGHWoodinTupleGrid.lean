import UltimateL_WoodinGHWoodinTupleStrata

/-! A real supplies arbitrarily long finite lists of reals by its
canonical natural-number grid. All these statements concern the native
length and native reals, not external standard lists. Every actual
finite list has such a simultaneous grid, without a choice principle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate GhWoodinGridRow / ghWoodinGridRow_m (w y i r) in M using Z.1, J :=
  ⟪Fn0_d(w,w,r) ∧ ∀ j v, rd_entry0_sat_l(j,v,r) ↔ j∈w ∧ ∃ k, oc_pair_sat_l(i,j,k) ∧ rd_entry0_sat_l(k,v,y)⟫
set_predicate GhWoodinGrid / ghWoodinGrid_m (w R n y t) in M using Z :=
  ⟪Fn0_d(n,R,t) ∧ ∀ i r, rd_entry0_sat_l(i,r,t) ↔ i∈n ∧ GhWoodinGridRow(w,y,i,r)⟫
set_predicate GhWoodinGridPack / ghWoodinGridPack_m (w R n y x) in M using Z,J,Z.1 :=
  ⟪∃ t, GhWoodinGrid(w,R,n,y,t) ∧ rs_pack_sat_l(w,t,x)⟫
set_predicate GhWoodinGridValue / ghWoodinGridValue_m (w n t k v) in M using J,Z.1 :=
  ⟪∃ i∈n, ∃ j∈w, oc_pair_sat_l(i,j,k) ∧ ∃ r, rd_entry0_sat_l(i,r,t) ∧ rd_entry0_sat_l(j,v,r)⟫

theorem gh_woodin_grid_row_unique {w y i r s : M.Domain} (a : GhWoodinGridRow Z w y i r)
    (b : GhWoodinGridRow Z w y i s) : r=s :=
  (fn0_function_l K a.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K b.1).1.1
    (fun j v => (a.2 j v).trans (b.2 j v).symm)

theorem gh_woodin_grid_row {w R y i : M.Domain} (real : Baire_d J w R) (yf : Fn0_d w w y)
    (iw : M.mem i w) : ∃ r, M.mem r R ∧ GhWoodinGridRow Z w y i r := by
  obtainₛ r,hrel,edges := ⟪j,v ∈ w | ∃ k, oc_pair_sat_l(i,j,k) ∧ rd_entry0_sat_l(k,v,y)⟫ using J
  have one j (jw : M.mem j w) : ∃ v, M.mem v w ∧ Rd_entry_d j v r := by
    obtain ⟨k,kp⟩ := oc_pair_exists_l J Z ((real.1.isOrdinal K).mem iw) ((real.1.isOrdinal K).mem jw)
    obtain ⟨v,vw,kv⟩ := yf.2.1 k (oc_pair_natural_l J Z real.1 iw jw kp)
    exact ⟨v,vw,(edges j v).mpr ⟨jw,vw,k,kp,kv⟩⟩
  have fn : M.IsSetFunctionFromTo J r w w := by
    refine ⟨⟨hrel.1,?_⟩,fun j => ⟨fun jw => (one j jw).imp fun _ h => h.2,fun ⟨v,jv⟩ => ((edges j v).mp jv).1⟩,one⟩
    intro j u v ju jv
    obtain ⟨_,_,k,kp,ku⟩ := (edges j u).mp ju
    obtain ⟨_,_,a,ap,av⟩ := (edges j v).mp jv
    obtain rfl := oc_pair_unique_l J Z kp ap
    exact (fn0_function_l K yf).1.2 k u v ku av
  refine ⟨r,(real.2 r).mpr fn,fn0_of_function_l K fn,fun j v => (edges j v).trans ⟨fun h => ⟨h.1,h.2.2⟩,?_⟩⟩
  rintro ⟨jw,k,kp,kv⟩
  exact ⟨jw,(yf.bound_l kv).2,k,kp,kv⟩

theorem gh_woodin_grid_exists {w R n y : M.Domain} (real : Baire_d J w R) (nw : M.mem n w) (yf : Fn0_d w w y) :
    ∃ t, GhWoodinGrid Z w R n y t := by
  have total i (hi : M.mem i n) := gh_woodin_grid_row Z real yf ((real.1.isOrdinal K).transitive n nw i hi)
  obtainₛ t,ft,edges := ⟪i ∈ n ↦ r ∈ R | GhWoodinGridRow(w,y,i,r)⟫ using J
  case unique => exact fun _ _ _ _ a b => gh_woodin_grid_row_unique Z a b
  case bound => exact fun _ r _ h => (real.2 r).mpr (fn0_function_l K h.1)
  exact ⟨t,fn0_of_function_l K ft,edges⟩

theorem gh_woodin_grid_subword {w R n m y s t : M.Domain} (sub : M.MemberSubset n m)
    (a : GhWoodinGrid Z w R n y s) (b : GhWoodinGrid Z w R m y t) : M.MemberSubset s t := by
  intro u us
  obtain ⟨i,r,kp⟩ := (fn0_function_l K a.1).1.1 u us
  obtain ⟨hn,row⟩ := (a.2 i r).mp ⟨u,kp,us⟩
  obtain ⟨q,k',qt⟩ := (b.2 i r).mpr ⟨sub i hn,row⟩
  exact J.unique k' kp ▸ qt

theorem gh_woodin_grid_pack {w R n y : M.Domain} (real : Baire_d J w R) (nw : M.mem n w) (yf : Fn0_d w w y) :
    ∃ x, M.mem x R ∧ GhWoodinGridPack Z w R n y x := by
  obtain ⟨t,gt⟩ := gh_woodin_grid_exists Z real nw yf
  obtain ⟨x,xr,xp,_⟩ := rs_pack_exists_l Z real nw (fn0_function_l K gt.1)
  exact ⟨x,xr,t,gt,xp⟩

theorem gh_woodin_grid_encode {w R n t : M.Domain} (real : Baire_d J w R) (nw : M.mem n w) (ft : Fn0_d n R t) :
    ∃ y, M.mem y R ∧ GhWoodinGrid Z w R n y t := by
  let ow := real.1.isOrdinal K
  obtain ⟨z,_,zw⟩ := real.1.1.1
  let A := GhWoodinGridValue Z w n t
  have single k v u (h : A k v) (g : A k u) : v=u := by
    obtain ⟨i,_,j,_,p,r,tr,rv⟩ := h
    obtain ⟨a,_,b,_,q,s,ts,su⟩ := g
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z p q
    obtain rfl := (fn0_function_l K ft).1.2 i r s tr ts
    exact ((real.2 r).mp (ft.bound_l tr).2).1.2 j v u rv su
  have vr k v (h : A k v) : M.mem v w := by
    obtain ⟨_,_,_,_,_,r,tr,jv⟩ := h
    exact ((real.2 r).mp (ft.bound_l tr).2).output_mem_of_pairMember jv
  obtainₛ y,rel,edges := ⟪k,v ∈ w | GhWoodinGridValue(w,n,t,k,v) ∨ (¬(∃ b, GhWoodinGridValue(w,n,t,k,b)) ∧ v=z)⟫ using J
  have one k (kw : M.mem k w) : ∃ v,M.mem v w ∧ Rd_entry_d k v y := by
    by_cases ex : ∃ v,A k v
    · obtain ⟨v,h⟩ := ex
      exact ⟨v,vr k v h,(edges k v).mpr ⟨kw,vr k v h,.inl h⟩⟩
    · exact ⟨z,zw,(edges k z).mpr ⟨kw,zw,.inr ⟨ex,rfl⟩⟩⟩
  have yf : M.IsSetFunctionFromTo J y w w := by
    refine ⟨⟨rel.1,?_⟩,fun k => ⟨fun kw => (one k kw).imp fun _ h => h.2,fun ⟨v,kv⟩ => ((edges k v).mp kv).1⟩,one⟩
    intro k a b ka kb
    rcases ((edges k a).mp ka).2.2 with ha|⟨na,az⟩ <;> rcases ((edges k b).mp kb).2.2 with hb|⟨nb,bz⟩
    · exact single k a b ha hb
    · exact (nb ⟨a,ha⟩).elim
    · exact (na ⟨b,hb⟩).elim
    · exact az.trans bz.symm
  have row i r (ir : Rd_entry_d i r t) : GhWoodinGridRow Z w y i r := by
    have inn := (ft.bound_l ir).1
    have ri := (real.2 r).mp (ft.bound_l ir).2
    refine ⟨fn0_of_function_l K ri,fun j v => ⟨?_,?_⟩⟩
    · intro jv
      have jw := ri.input_mem_of_pairMember jv
      have iw := ow.transitive n nw i inn
      obtain ⟨k,pk⟩ := oc_pair_exists_l J Z (ow.mem iw) (ow.mem jw)
      exact ⟨jw,k,pk,(edges k v).mpr ⟨oc_pair_natural_l J Z real.1 iw jw pk,ri.output_mem_of_pairMember jv,
        .inl ⟨i,inn,j,jw,pk,r,ir,jv⟩⟩⟩
    · rintro ⟨jw,k,pk,kv⟩
      obtain ⟨u,uw,ju⟩ := ri.2.2 j jw
      have au : A k u := ⟨i,inn,j,jw,pk,r,ir,ju⟩
      have ku := (edges k u).mpr ⟨yf.input_mem_of_pairMember kv,uw,.inl au⟩
      exact yf.1.2 k u v ku kv ▸ ju
  refine ⟨y,(real.2 y).mpr yf,ft,fun i r => ⟨fun ir => ⟨(ft.bound_l ir).1,row i r ir⟩,?_⟩⟩
  rintro ⟨hi,rr⟩
  obtain ⟨a,_,ia⟩ := ft.2.1 i hi
  exact gh_woodin_grid_row_unique Z (row i a ia) rr ▸ ia

#print axioms gh_woodin_grid_row_unique
#print axioms gh_woodin_grid_row
#print axioms gh_woodin_grid_exists
#print axioms gh_woodin_grid_subword
#print axioms gh_woodin_grid_pack
#print axioms gh_woodin_grid_encode
end UltimateL.Intro.RankMarker
