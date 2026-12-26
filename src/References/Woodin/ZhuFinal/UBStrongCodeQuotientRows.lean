import UBStrongCodeRowRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpQAtom / vpQAtom_m (U G t k q r) in M :=
  ⟪∃ key R,kpair0_sat_l(key,t,k) ∧ rd_entry0_sat_l(key,R,G) ∧ VpClassLift(U,R,q,r)⟫

theorem vp_qatom_read {U G C B t k q r key R : M.Domain}
    (Gf : M.IsSetFunctionFromTo J G C B) (pair : KPair_d M key t k) (kr : Rd_entry_d key R G) :
    VpQAtom U G t k q r ↔ VpClassLift U R q r := by
  constructor
  · rintro ⟨key',R',pair',kr',h⟩
    have same := kpair_unique_l M Z.1 pair' pair
    subst key'
    exact Gf.1.2 key R' R kr' kr ▸ h
  · exact fun h=>⟨key,R,pair,kr,h⟩

/-- The actual quotient fields, prior to choosing the unique bottom.
The digit table is literally a relation on Q × (omega × omega). -/
structure VpQFields (U G Q Kd t0 t1 t3 t4 t5 k0 C B L E T : M.Domain) : Prop where
  cond : ∀ q,M.mem q C ↔ M.mem q Q ∧ VpQAtom U G t0 k0 q q
  dense : ∀ q,M.mem q B ↔ M.mem q Q ∧ VpQAtom U G t1 k0 q q
  order : ∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ VpQAtom U G t3 k0 q r
  incidence : ∀ q r,Rd_entry_d q r E ↔ M.mem q Q ∧ M.mem r Q ∧ VpQAtom U G t4 k0 q r
  digits : ∀ q k,Rd_entry_d q k T ↔ M.mem q Q ∧ M.mem k Kd ∧ VpQAtom U G t5 k q q

include Z in
theorem vp_quotient_fields {U G Q Kd t0 t1 t3 t4 t5 k0 : M.Domain} :
    ∃ C B L E T,VpQFields U G Q Kd t0 t1 t3 t4 t5 k0 C B L E T := by
  obtainₛ C,cl := ⟪q ∈ Q | VpQAtom(U,G,t0,k0,q,q)⟫
  obtainₛ B,bl := ⟪q ∈ Q | VpQAtom(U,G,t1,k0,q,q)⟫
  obtainₛ L,_rel,ll := ⟪q,r ∈ Q | VpQAtom(U,G,t3,k0,q,r)⟫ using J
  obtainₛ E,_rel,el := ⟪q,r ∈ Q | VpQAtom(U,G,t4,k0,q,r)⟫ using J
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K Q Kd
  obtainₛ T,tl := ⟪x ∈ P | ∃ q k,kpair0_sat_l(x,q,k) ∧ VpQAtom(U,G,t5,k,q,q)⟫
  refine ⟨C,B,L,E,T,cl,bl,ll,el,fun q k=>?_⟩
  constructor
  · rintro ⟨x,qk,xt⟩
    obtain ⟨xp,q',k',qk',h⟩ := (tl x).mp xt
    obtain ⟨rfl,rfl⟩ := J.injective qk' qk
    obtain ⟨q',qq,k',kk,qk'⟩ := (prod x).mp xp
    obtain ⟨rfl,rfl⟩ := J.injective qk' qk
    exact ⟨qq,kk,h⟩
  · rintro ⟨qq,kk,h⟩
    obtain ⟨x,xqk⟩ := J.total q k
    exact ⟨x,xqk,(tl x).mpr ⟨(prod x).mpr ⟨q,qq,k,kk,xqk⟩,q,k,xqk,h⟩⟩

/-- Exact row semantics at an arbitrary pointwise chart or full
factor partial isomorphism. This is the only atomic lookup lemma
needed for induced code equality. -/
theorem vp_quotal_atom_at {w D U G Q Kd C B cf d V a t0 t1 t2 t3 t4 t5 t k i j q r v : M.Domain}
    (Gf : M.IsSetFunctionFromTo J G C B)
    (cp : M.IsCartesianProduct J C w Kd)
    (rows : ∀ key R t k,Rd_entry_d key R G → KPair_d M key t k →
      VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R)
    (tw : M.mem t w) (kk : M.mem k Kd)
    (dd : M.mem d D) (iv : M.mem i V) (jv : M.mem j V)
    (iso : VpPartialIso U G d a Q v) (iq : Rd_entry_d i q v) (jr : Rd_entry_d j r v) :
    VpQAtom U G t k q r ↔ VpCodeAtom cf d i j t k t0 t1 t2 t3 t4 t5 := by
  obtain ⟨key,pair⟩ := J.total t k
  have keyC := (cp key).mpr ⟨t,tw,k,kk,pair⟩
  obtain ⟨R,_,kr⟩ := Gf.2.2 key keyC
  exact (vp_qatom_read Z Gf pair kr).trans
    ((iso.2.2 key R i j q r kr iq jr).symm.trans
      ((vp_code_row_read Z (d:=d) (i:=i) (j:=j) (rows key R t k kr pair)).trans
        ⟨fun h=>h.2.2.2,fun h=>⟨dd,iv,jv,h⟩⟩))

#print axioms vp_quotient_fields
#print axioms vp_quotal_atom_at
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
