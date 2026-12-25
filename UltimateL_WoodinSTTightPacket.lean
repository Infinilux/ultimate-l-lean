import UltimateL_WoodinSTNativeFamily

/-! A bounded packet from the native decoder may have arbitrary
garbage outside the two queried slices. Trim it, bottom up, without
increasing its bound. This gives a unique, definable *encoding*,
not just uniqueness of what a chosen packet decodes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R δ z S e β H L F Q P P' A B C D : M.Domain}

set_predicate GhSTZip / ghSTZip_m (z w C A B) in M using J :=
  ⟪∀ j, j ∈ C ↔ (∃ i ∈ A, oc_pair_sat_l(z,i,j)) ∨ (∃ i ∈ B, oc_pair_sat_l(w,i,j))⟫

private theorem zip_unique {C' : M.Domain} (h : GhSTZip Z z w C A B)
    (g : GhSTZip Z z w C' A B) : C=C' :=
  Z.1.eq_of_same_members _ _ fun j => (h j).trans (g j).symm

private theorem trim {A' B' : M.Domain}
    (zw : M.mem z w) (duo : GhOrdDuo Z z w C A B)
    (a : M.MemberSubset A' A) (b : M.MemberSubset B' B) :
    ∃ C', M.MemberSubset C' C ∧ GhSTZip Z z w C' A' B' ∧ GhOrdDuo Z z w C' A' B' := by
  obtainₛ U,cut := ⟪j ∈ C | (∃ i ∈ A', oc_pair_sat_l(z,i,j)) ∨ (∃ i ∈ B', oc_pair_sat_l(w,i,j))⟫ using J
  have exactZip : GhSTZip Z z w U A' B' := by
    intro j
    refine ⟨fun hj => ((cut j).mp hj).2,fun h => (cut j).mpr ⟨?_,h⟩⟩
    rcases h with ⟨i,ia,p⟩ | ⟨i,ib,p⟩
    · obtain ⟨k,kc,q⟩ := (duo.1 i).mp (a i ia)
      exact oc_pair_unique_l J Z q p ▸ kc
    · obtain ⟨k,kc,q⟩ := (duo.2 i).mp (b i ib)
      exact oc_pair_unique_l J Z q p ▸ kc
  have ne : z≠w := fun h => KP.mem_irrefl_d K w (h ▸ zw)
  refine ⟨U,fun i h => ((cut i).mp h).1,exactZip,?_,?_⟩
  · intro i
    constructor
    · intro ia
      obtain ⟨j,_,p⟩ := (duo.1 i).mp (a i ia)
      exact ⟨j,(exactZip j).mpr (.inl ⟨i,ia,p⟩),p⟩
    rintro ⟨j,ju,p⟩
    rcases (exactZip j).mp ju with ⟨k,ka,q⟩ | ⟨k,_,q⟩
    · exact (oc_pair_injective_l J Z q p).2 ▸ ka
    exact (ne (oc_pair_injective_l J Z p q).1).elim
  intro i
  constructor
  · intro ib
    obtain ⟨j,_,p⟩ := (duo.2 i).mp (b i ib)
    exact ⟨j,(exactZip j).mpr (.inr ⟨i,ib,p⟩),p⟩
  rintro ⟨j,ju,p⟩
  rcases (exactZip j).mp ju with ⟨k,_,q⟩ | ⟨k,kb,q⟩
  · exact (ne (oc_pair_injective_l J Z q p).1).elim
  exact (oc_pair_injective_l J Z q p).2 ▸ kb

variable (left right : Bool) in
set_predicate GhSTField / ghSTField_m (w G T) in M using Z, Z.1, J :=
  ⟪∀ j, j ∈ T ↔ ∃ p ∈ G, GhEdgeNumber[left,right] (w,p,j)⟫

private theorem field_unique {l r : Bool} (h : GhSTField Z l r w A B)
    (g : GhSTField Z l r w A C) : B=C :=
  Z.1.eq_of_same_members _ _ fun i => (h i).trans (g i).symm

set_option maxHeartbeats 4000000 in
set_predicate GhSTPacket / ghSTPacket_m (w z e P) in M using Z, Z.1, J :=
  ⟪∃ β H L F Q U V T a b c d h f g j,
    GhSTRowPack(e,β,H,L,F,Q) ∧
    GhSTZip(z,w,P,w,U) ∧ GhSTZip(z,w,U,V,T) ∧ GhSTZip(z,w,V,a,b) ∧ GhSTZip(z,w,T,c,d) ∧
    GhSTZip(z,w,a,β,β) ∧ GhSTZip(z,w,b,L,h) ∧ GhSTZip(z,w,c,f,g) ∧ GhSTZip(z,w,d,j,j) ∧
    GhSTField[false,false] (w,H,h) ∧ GhSTField[false,true] (w,F,f) ∧
    GhSTField[false,false] (w,Q,g) ∧ GhSTField[true,true] (w,z,j)⟫

theorem gh_st_packet_unique (h : GhSTPacket Z w z e P) (k : GhSTPacket Z w z e P') : P=P' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,a0,a1,a2,a3,a4,a5,a6,a7,r,s,t,u⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,b0,b1,b2,b3,b4,b5,b6,b7,v,x,y,o⟩ := k
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z p q
  obtain rfl := field_unique Z r v
  obtain rfl := field_unique Z s x
  obtain rfl := field_unique Z t y
  obtain rfl := field_unique Z u o
  obtain rfl := zip_unique Z a4 b4
  obtain rfl := zip_unique Z a5 b5
  obtain rfl := zip_unique Z a6 b6
  obtain rfl := zip_unique Z a7 b7
  obtain rfl := zip_unique Z a2 b2
  obtain rfl := zip_unique Z a3 b3
  obtain rfl := zip_unique Z a1 b1
  exact zip_unique Z a0 b0

set_option maxHeartbeats 2000000 in
theorem gh_st_packet_exists (hw : M.IsOmega w) (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ) (fs : Fseq_space_d J w w S)
    (bd : M.mem β δ) (pack : GhSTRowPack (M:=M) e β H L F Q)
    (row : GhLocalBooleanRow (M:=M) β S β H L F Q) :
    ∃ P τ, GhSTPacket Z w z e P ∧ M.mem τ δ ∧ M.MemberSubset P τ ∧
      GhBooleanPacket Z w z S P w β β H L F Q z z := by
  have emp : GhPrefixTable (M:=M) S z := fun p pz => (hz p pz).elim
  obtain ⟨τ,v,td,_,sub,U,V,T,a,b,c,d,h,f,g,j,k,a0,a1,a2,a3,a4,a5,a6,a7,hs,bf,qg,cj,dk⟩ :=
    gh_boolean_packet_bounded Z hw zw inf wd wd bd fs row emp emp
  have eq : j=k := Z.1.eq_of_same_members _ _ fun i => (cj.2 i).trans (dk.2 i).symm
  subst k
  have self (t : M.Domain) : M.MemberSubset t t := fun _ => id
  obtain ⟨_,asub,az,a'⟩ := trim Z zw a4 (self β) (self β)
  obtain ⟨_,bsub,bz,b'⟩ := trim Z zw a5 (self L) (self h)
  obtain ⟨_,csub,cz,c'⟩ := trim Z zw a6 (self f) (self g)
  obtain ⟨_,dsub,dz,d'⟩ := trim Z zw a7 (self j) (self j)
  obtain ⟨_,vsub,vz,v'⟩ := trim Z zw a2 asub bsub
  obtain ⟨_,tsub,tz,t'⟩ := trim Z zw a3 csub dsub
  obtain ⟨_,usub,uz,u'⟩ := trim Z zw a1 vsub tsub
  obtain ⟨P,psub,pz,p'⟩ := trim Z zw a0 (self w) usub
  refine ⟨P,τ,?_,td,fun i pi => sub i (psub i pi),?_⟩
  · exact ⟨β,H,L,F,Q,_,_,_,_,_,_,_,h,f,g,j,pack,pz,uz,vz,tz,az,bz,cz,dz,hs.2,bf.2,qg.2,cj.2⟩
  exact ⟨_,_,_,_,_,_,_,h,f,g,j,j,p',u',v',t',a',b',c',d',hs,bf,qg,cj,dk⟩

#print axioms gh_st_packet_exists
#print axioms gh_st_packet_unique
end UltimateL.Intro.RankMarker
