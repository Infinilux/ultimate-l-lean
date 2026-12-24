import UltimateL_WoodinGHLarsonOrdinalRelabel

/-! A single-valued native formula for the ordinal relabeling, allowing
Replacement to collect the charts. The pair shapes prevent junk entries. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonOrdinalCodeNative / ghLarsonOrdinalCodeNative_m (α Q B τ ep er U V W) in M :=
  ⟪(∀ i j, rd_entry0_sat_l(i,j,U) ↔ ∃ p q,
    rd_entry0_sat_l(i,p,ep) ∧ rd_entry0_sat_l(j,q,ep) ∧ rd_entry0_sat_l(p,q,Q)) ∧
    (∀ j row, rd_entry0_sat_l(j,row,V) ↔ ∃ s C,
    rd_entry0_sat_l(j,s,er) ∧ rd_entry0_sat_l(s,C,B) ∧ GhLarsonRelabelRow(α,ep,C,row)) ∧
    (∀ i n m, GhLarsonNamePair(W,i,n,m) ↔
    ∃ p, rd_entry0_sat_l(i,p,ep) ∧ GhLarsonNamePair(τ,p,n,m)) ∧
    (∀ u ∈ U, ∃ i j, kpair0_sat_l(u,i,j)) ∧
    (∀ u ∈ V, ∃ i j, kpair0_sat_l(u,i,j)) ∧
    (∀ u ∈ W, ∃ i t n m, kpair0_sat_l(u,i,t) ∧ kpair0_sat_l(t,n,m))⟫

include Z in
theorem gh_larson_ordinal_code_native_unique {α Q B τ ep er U V W U' V' W' : M.Domain}
    (l : GhLarsonOrdinalCodeNative (M:=M) α Q B τ ep er U V W)
    (r : GhLarsonOrdinalCodeNative (M:=M) α Q B τ ep er U' V' W') :
    U=U' ∧ V=V' ∧ W=W' := by
  have order : U=U' := (show M.IsSetRelation J U from l.2.2.2.1).eq_of_pairMember_iff
    Z.1 r.2.2.2.1 (fun i j => (l.1 i j).trans (r.1 i j).symm)
  have rows : V=V' := (show M.IsSetRelation J V from l.2.2.2.2.1).eq_of_pairMember_iff
    Z.1 r.2.2.2.2.1 (fun i j => (l.2.1 i j).trans (r.2.1 i j).symm)
  have inclusion {A A'} (a : GhLarsonOrdinalCodeNative (M:=M) α Q B τ ep er U V A)
      (b : GhLarsonOrdinalCodeNative (M:=M) α Q B τ ep er U' V' A') :
      M.MemberSubset A A' := by
    intro u ut
    obtain ⟨i,t,n,m,uit,tnm⟩ := a.2.2.2.2.2 u ut
    have left : GhLarsonNamePair A i n m := ⟨t,tnm,u,uit,ut⟩
    obtain ⟨t',tnm',u',uit',ut'⟩ := (b.2.2.1 i n m).mpr ((a.2.2.1 i n m).mp left)
    obtain rfl := J.unique tnm tnm'
    exact J.unique uit' uit ▸ ut'
  have rev : M.MemberSubset W' W := by
    intro u ut
    obtain ⟨i,t,n,m,uit,tnm⟩ := r.2.2.2.2.2 u ut
    have right : GhLarsonNamePair W' i n m := ⟨t,tnm,u,uit,ut⟩
    obtain ⟨t',tnm',u',uit',ut'⟩ := (l.2.2.1 i n m).mpr ((r.2.2.1 i n m).mp right)
    obtain rfl := J.unique tnm tnm'
    exact J.unique uit' uit ▸ ut'
  exact ⟨order,rows,Z.1.eq_of_same_members W W' fun u => ⟨inclusion l r u,rev u⟩⟩

include Z in
theorem gh_larson_ordinal_code_native_exists
    {w α β P S Q B τ ep er : M.Domain}
    (pf : Fn0_d α P ep) (rf : Fn0_d β S er) (bf : M.IsSetFunction J B)
    (bd : M.IsDomainOf J S B)
    (digits : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w) :
    ∃ U V W, GhLarsonOrdinalCodeNative (M:=M) α Q B τ ep er U V W ∧
      GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er U V W ∧
      M.IsSetFunction J V ∧ M.IsDomainOf J β V := by
  obtain ⟨U,V,W,rel,vFn,vDom⟩ := gh_larson_ordinal_relabel Z pf rf bf bd digits
  exact ⟨U,V,W,⟨rel.order,rel.rows,rel.name,rel.orderPairs,vFn.1,rel.namePairs⟩,rel,vFn,vDom⟩

#print axioms gh_larson_ordinal_code_native_unique
#print axioms gh_larson_ordinal_code_native_exists
end UltimateL.Intro.RankMarker
