import ColumnBranchExtension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate NatTriple / natTriple_m (i j n k) in M using J :=
  ⟪∃ l,Oc_pair_d(i,j,l) ∧ Oc_pair_d(l,n,k)⟫
set_predicate EnumBit / enumBit_m (w g k) in M using Z, J :=
  ⟪∃ i ∈ w,∃ j ∈ w,∃ n ∈ w,NatTriple(i,j,n,k) ∧
    ∃ y,rd_entry0_sat_l(i,y,g) ∧ rd_entry0_sat_l(j,n,y)⟫

include Z in
theorem nat_triple_exists {w i j n : M.Domain} (hw : M.IsOmega w)
    (iw : M.mem i w) (jw : M.mem j w) (nw : M.mem n w) :
    ∃ k,M.mem k w ∧ NatTriple Z i j n k := by
  have o := hw.isOrdinal K
  obtain ⟨l,ij⟩ := oc_pair_exists_l J Z (o.mem iw) (o.mem jw)
  have lw := oc_pair_natural_l J Z hw iw jw ij
  obtain ⟨k,ln⟩ := oc_pair_exists_l J Z (o.mem lw) (o.mem nw)
  exact ⟨k,oc_pair_natural_l J Z hw lw nw ln,l,ij,ln⟩

include Z in
theorem nat_triple_injective {i j n i' j' n' k : M.Domain}
    (x : NatTriple Z i j n k) (y : NatTriple Z i' j' n' k) : i=i' ∧ j=j' ∧ n=n' := by
  obtain ⟨a,ia,ak⟩ := x
  obtain ⟨b,ib,bk⟩ := y
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z ak bk
  have eq := oc_pair_injective_l J Z ia ib
  exact ⟨eq.1,eq.2,rfl⟩

include Z in
theorem make_enum_bits {w R g one : M.Domain}
    (real : Baire_d J w R) :
    ∃ b,∀ i j n k,M.mem i w → M.mem j w → M.mem n w → NatTriple Z i j n k →
      (Rd_entry_d k one b ↔ ∃ y,Rd_entry_d i y g ∧ Rd_entry_d j n y) := by
  obtain ⟨A,ar⟩ := KP.exists_singleton K one
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct Z J w A
  obtainₛ b,br := ⟪p ∈ P | ∃ k ∈ w,kpair0_sat_l(p,k,one) ∧ EnumBit(w,g,k)⟫
  refine ⟨b,?_⟩
  intro i j n k iw jw nw triple
  obtain ⟨l,ij,ln⟩ := triple
  have kw := oc_pair_natural_l J Z real.1 (oc_pair_natural_l J Z real.1 iw jw ij) nw ln
  constructor
  · rintro ⟨p,pk,pb⟩
    obtain ⟨_,v,vw,pv,i',i'w,j',j'w,n',n'w,t,y,iy,jy⟩ := (br p).mp pb
    have eq := (kpair_injective_l M pv pk).1
    subst v
    obtain ⟨rfl,rfl,rfl⟩ := nat_triple_injective Z ⟨l,ij,ln⟩ t
    exact ⟨y,iy,jy⟩
  · rintro ⟨y,iy,jy⟩
    obtain ⟨p,pk⟩ := J.total k one
    exact ⟨p,pk,(br p).mpr ⟨(pr p).mpr ⟨k,kw,one,(ar one).mpr rfl,pk⟩,k,kw,pk,i,iw,j,jw,n,nw,⟨l,ij,ln⟩,y,iy,jy⟩⟩

#print axioms make_enum_bits
end UltimateL.RouteCol
