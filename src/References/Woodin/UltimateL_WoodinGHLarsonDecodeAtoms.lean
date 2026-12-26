import UltimateL_WoodinGHDiagonalReply
import UltimateL_WoodinGHLarsonConcreteCheck

/-! Read an actual ordinal-indexed chart as the four pieces of a
Larson code. Dense rows are collected at every flagged index, whether
or not the row has members. Digits are coded with native pair graphs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonDigitLabel / ghLarsonDigitLabel_m (F n m k) in M :=
  ⟪∃ t, kpair0_sat_l(t,n,m) ∧ rd_entry0_sat_l(t,k,F)⟫

set_predicate GhLarsonAtomHitRow / ghLarsonAtomHitRow_m (G X h i C) in M :=
  ⟪∀ p, p ∈ C ↔ p ∈ X ∧ GhSliceGlobalRel(G,h,i,p)⟫

/-- Reads the exact atoms without assuming either a forcing axiom or
even consistency of the input relation chart. When the input atoms
already imply membership in P, the read laws recover those bounds. -/
structure GhLarsonDecodedAtoms
    (w X G F pc bc oc hc P I Q B τ W : M.Domain) : Prop where
  conditions : ∀ p, M.mem p P ↔ M.mem p X ∧ GhSliceGlobalRel G pc p p
  indices : ∀ i, M.mem i I ↔ M.mem i X ∧ GhSliceGlobalRel G bc i i
  order : ∀ p q, Rd_entry_d p q Q ↔ M.mem p X ∧ M.mem q X ∧ GhSliceGlobalRel G oc p q
  dense : Fn0_d I W B
  row : ∀ i C, Rd_entry_d i C B ↔ M.mem i I ∧ GhLarsonAtomHitRow G X hc i C
  digit : ∀ p n m, GhLarsonNamePair τ p n m ↔
    M.mem p X ∧ M.mem n w ∧ M.mem m w ∧
      ∃ k, M.mem k w ∧ GhLarsonDigitLabel F n m k ∧ GhSliceGlobalRel G k p p

include Z in
private theorem gh_larson_decode_digit_exists (w X G F : M.Domain) :
    ∃ τ, ∀ p n m, GhLarsonNamePair τ p n m ↔
      M.mem p X ∧ M.mem n w ∧ M.mem m w ∧
        ∃ k, M.mem k w ∧ GhLarsonDigitLabel F n m k ∧ GhSliceGlobalRel G k p p := by
  obtainₛ W,ww := ⟪w × w⟫ using J
  obtainₛ A,pw := ⟪X × W⟫ using J
  obtainₛ τ,tt := ⟪u ∈ A | ∃ p ∈ X, ∃ n ∈ w, ∃ m ∈ w, ∃ t ∈ W,
       kpair0_sat_l(t,n,m) ∧ kpair0_sat_l(u,p,t) ∧ ∃ k ∈ w,
       GhLarsonDigitLabel(F,n,m,k) ∧ GhSliceGlobalRel(G,k,p,p)⟫ using J
  refine ⟨τ,fun p n m => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,u,hu,ut⟩
    obtain ⟨_,q,qx,i,iw,j,jw,v,_,hv,uv,k,kw,lab,bit⟩ := (tt u).mp ut
    obtain ⟨rfl,rfl⟩ := J.injective hu uv
    obtain ⟨rfl,rfl⟩ := J.injective ht hv
    exact ⟨qx,iw,jw,k,kw,lab,bit⟩
  · rintro ⟨px,nw,mw,k,kw,lab,bit⟩
    obtain ⟨t,ht⟩ := J.total n m
    obtain ⟨u,hu⟩ := J.total p t
    have tw := (ww t).mpr ⟨n,nw,m,mw,ht⟩
    exact ⟨t,ht,u,hu,(tt u).mpr ⟨(pw u).mpr ⟨p,px,t,tw,hu⟩,
      p,px,n,nw,m,mw,t,tw,ht,hu,k,kw,lab,bit⟩⟩

include Z in
theorem gh_larson_decode_atoms (w X G F pc bc oc hc : M.Domain) :
    ∃ P I Q B τ W, GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W := by
  obtainₛ P,pp := ⟪p ∈ X | GhSliceGlobalRel(G,pc,p,p)⟫ using J
  obtainₛ I,ii := ⟪i ∈ X | GhSliceGlobalRel(G,bc,i,i)⟫ using J
  obtainₛ Q,qrel,qq := ⟪p,q ∈ X | GhSliceGlobalRel(G,oc,p,q)⟫ using J
  obtainₛ W,ww := ⟪𝒫(X)⟫
  obtainₛ (point) B,bf,bb := ⟪i ∈ I ↦ C ∈ W | GhLarsonAtomHitRow(G,X,hc,i,C)⟫ using J
  case value =>
    intro i _
    obtainₛ C,cc := ⟪p ∈ X | GhSliceGlobalRel(G,hc,i,p)⟫ using J
    refine ⟨C,(ww C).mpr (fun p cp => ((cc p).mp cp).1),cc,fun V vv => ?_⟩
    exact Z.1.eq_of_same_members C V (fun p => (cc p).trans (vv p).symm)
  obtain ⟨τ,tt⟩ := gh_larson_decode_digit_exists Z w X G F
  refine ⟨P,I,Q,B,τ,W,pp,ii,qq,fn0_of_function_l K bf,?_,tt⟩
  intro i C
  constructor
  · intro h
    exact ⟨((bb i C).mp h).1,((bb i C).mp h).2⟩
  · rintro ⟨ix,cc⟩
    exact (bb i C).mpr ⟨ix,cc⟩

theorem GhLarsonDecodedAtoms.dense_index
    {w X G F pc bc oc hc P I Q B τ W : M.Domain}
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    {i : M.Domain} (ix : M.mem i X) :
    (∃ R, Rd_entry_d i R B) ↔ GhSliceGlobalRel G bc i i := by
  constructor
  · rintro ⟨R,ir⟩
    exact ((C.indices i).mp ((C.row i R).mp ir).1).2
  · intro atom
    obtain ⟨R,_,ir⟩ := C.dense.2.1 i ((C.indices i).mpr ⟨ix,atom⟩)
    exact ⟨R,ir⟩

include Z in
theorem GhLarsonDecodedAtoms.read_digit
    {w X G F T pc bc oc hc P I Q B τ W : M.Domain}
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (FF : Fn0_d T w F) {p n m t k : M.Domain}
    (px : M.mem p X) (nw : M.mem n w) (mw : M.mem m w)
    (tnm : KPair_d M t n m) (tk : Rd_entry_d t k F) :
    GhLarsonNamePair τ p n m ↔ GhSliceGlobalRel G k p p := by
  constructor
  · intro hh
    obtain ⟨_,_,_,j,_,lab,bit⟩ := (C.digit p n m).mp hh
    obtain ⟨v,vnm,vj⟩ := lab
    have eq : v = t := J.unique vnm tnm
    subst v
    have eq := (fn0_function_l K FF).1.2 t j k vj tk
    exact eq ▸ bit
  · intro h
    exact (C.digit p n m).mpr ⟨px,nw,mw,k,(FF.bound_l tk).2,⟨t,tnm,tk⟩,h⟩

#print axioms gh_larson_decode_atoms
#print axioms GhLarsonDecodedAtoms.read_digit
end UltimateL.Intro.RankMarker
