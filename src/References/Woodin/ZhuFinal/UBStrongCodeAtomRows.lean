import UBStrongCodeIndexImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2600000

set_predicate VpLocalTuple / vpLocalTuple_m (cf d a b l z E T) in M :=
  ⟪∃ c,rd_entry0_sat_l(d,c,cf) ∧ VpCodeTuple(c,a,b,l,z,E,T)⟫

set_predicate VpCodeAtom / vpCodeAtom_m (cf d i j t k t0 t1 t2 t3 t4 t5) in M :=
  ⟪∃ a b l z E T,VpLocalTuple(cf,d,a,b,l,z,E,T) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(t,t0) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ i ∈ a) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,t1) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ i ∈ b) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,t2) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧
       Formula.satisfies_extensionalEq_iff_eq(i,z)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,t3) ∧ i ∈ a ∧ j ∈ a ∧ rd_entry0_sat_l(i,j,l)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,t4) ∧ i ∈ b ∧ j ∈ a ∧ rd_entry0_sat_l(i,j,E)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,t5) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ i ∈ a ∧ rd_entry0_sat_l(i,k,T)))⟫

set_predicate VpCodeRow / vpCodeRow_m (cf D V t k t0 t1 t2 t3 t4 t5 R) in M :=
  ⟪∀ q,q ∈ R ↔ ∃ d ∈ D,∃ i ∈ V,∃ j ∈ V,∃ p,kpair0_sat_l(q,d,p) ∧
    kpair0_sat_l(p,i,j) ∧ VpCodeAtom(cf,d,i,j,t,k,t0,t1,t2,t3,t4,t5)⟫

include Z in
theorem vp_code_row_exists {cf D V t k t0 t1 t2 t3 t4 t5 : M.Domain} :
    ∃ R,VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R := by
  obtain ⟨P,pp⟩ := KP.kprod_exists_l K V V
  obtain ⟨Q,qp⟩ := KP.kprod_exists_l K D P
  obtainₛ R,rl := ⟪q ∈ Q | ∃ d ∈ D,∃ i ∈ V,∃ j ∈ V,∃ p,kpair0_sat_l(q,d,p) ∧
    kpair0_sat_l(p,i,j) ∧ VpCodeAtom(cf,d,i,j,t,k,t0,t1,t2,t3,t4,t5)⟫
  refine ⟨R,fun q=>(rl q).trans ⟨And.right,?_⟩⟩
  rintro ⟨d,dd,i,iv,j,jv,p,qdp,pij,h⟩
  exact ⟨(qp q).mpr ⟨d,dd,p,(pp p).mpr ⟨i,iv,j,jv,pij⟩,qdp⟩,d,dd,i,iv,j,jv,p,qdp,pij,h⟩

include Z in
theorem vp_code_row_read {cf D V t k t0 t1 t2 t3 t4 t5 R d i j : M.Domain}
    (row : VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R) :
    VpHere R d i j ↔ M.mem d D ∧ M.mem i V ∧ M.mem j V ∧ VpCodeAtom cf d i j t k t0 t1 t2 t3 t4 t5 := by
  constructor
  · rintro ⟨p,pij,q,qdp,qr⟩
    obtain ⟨d',dd,i',iv,j',jv,p',qdp',pij',h⟩ := (row q).mp qr
    obtain ⟨rfl,rfl⟩ := J.injective qdp' qdp
    obtain ⟨rfl,rfl⟩ := J.injective pij' pij
    exact ⟨dd,iv,jv,h⟩
  · rintro ⟨dd,iv,jv,h⟩
    obtain ⟨p,pij⟩ := J.total i j
    obtain ⟨q,qdp⟩ := J.total d p
    exact ⟨p,pij,q,qdp,(row q).mpr ⟨d,dd,i,iv,j,jv,p,qdp,pij,h⟩⟩

/-- All six kinds of row are a single actual countable signature
indexed by w × (w × w), including every internal digit coordinate. -/
theorem vp_code_row_family {w cf D V t0 t1 t2 t3 t4 t5 : M.Domain}
    (hw : M.IsOmega w) :
    ∃ Kd C G B,M.IsCartesianProduct J Kd w w ∧ M.IsCartesianProduct J C w Kd ∧
      M.CardinalLessOrEqual J C w ∧ M.IsSetFunctionFromTo J G C B ∧
      ∀ key R t k,Rd_entry_d key R G → KPair_d M key t k →
        VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R := by
  obtain ⟨Kd,kp⟩ := KP.kprod_exists_l K w w
  obtain ⟨C,cp⟩ := KP.kprod_exists_l K w Kd
  obtain ⟨id,idf⟩ := ZF.exists_identityBijection Z J w
  have ctKd := ZF.countable_product_l J Z hw ⟨id,idf.1⟩ ⟨id,idf.1⟩ kp
  have ct := ZF.countable_product_l J Z hw ⟨id,idf.1⟩ ctKd cp
  obtain ⟨P,pp⟩ := KP.kprod_exists_l K V V
  obtain ⟨Q,qp⟩ := KP.kprod_exists_l K D P
  obtainₛ B,pow := ⟪𝒫(Q)⟫
  obtainₛ (point) G,Gf,gl := ⟪key ∈ C ↦ R ∈ B | ∃ t k,kpair0_sat_l(key,t,k) ∧
    VpCodeRow(cf,D,V,t,k,t0,t1,t2,t3,t4,t5,R)⟫ using J
  case value =>
    intro key keyC
    obtain ⟨t,tw,k,kKd,pair⟩ := (cp key).mp keyC
    obtain ⟨R,row⟩ := vp_code_row_exists Z (cf:=cf) (D:=D) (V:=V) (t:=t) (k:=k)
      (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5)
    have rb := pow R |>.mpr (fun q qr=>by
      obtain ⟨d,dd,i,iv,j,jv,p,qdp,pij,_⟩ := (row q).mp qr
      exact (qp q).mpr ⟨d,dd,p,(pp p).mpr ⟨i,iv,j,jv,pij⟩,qdp⟩)
    refine ⟨R,rb,⟨t,k,pair,row⟩,?_⟩
    rintro R' ⟨t',k',pair',row'⟩
    obtain ⟨rfl,rfl⟩ := J.injective pair' pair
    exact Z.1.eq_of_same_members R R' fun q=>(row q).trans (row' q).symm
  refine ⟨Kd,C,G,B,kp,cp,ct,Gf,fun key R t k kr pair=>?_⟩
  obtain ⟨_,t',k',pair',row⟩ := (gl key R).mp kr
  obtain ⟨rfl,rfl⟩ := J.injective pair' pair
  exact row

#print axioms vp_code_row_family
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
