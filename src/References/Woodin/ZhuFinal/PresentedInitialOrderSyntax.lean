import PresentedInitialOrderMap
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

/-- Relation slots [H,D,E,C,G], ordinal slot t. -/
def initialMapBodyCode : VpSmall 1 5 :=
 .and (diagField 3 0)
 (.and (.allO (.allO (VpSmall.imp (.bit 0 1 0)
   (.and (diagField 1 1) (.and (diagField 3 0) (.bit 4 0 2))))))
 (.and (.allO (VpSmall.imp (diagField 1 0) (.exO (.bit 0 1 0))))
 (.and (.allO (.allO (.allO (VpSmall.imp (.and (.bit 0 2 1) (.bit 0 2 0)) (.eq 1 0)))))
 (.and (.allO (.allO (.allO (VpSmall.imp (.and (.bit 0 2 0) (.bit 0 1 0)) (.eq 2 1)))))
 (.and (.allO (VpSmall.imp (.and (diagField 3 0) (.bit 4 0 1)) (.exO (.bit 0 0 1))))
       (.allO (.allO (.allO (.allO (VpSmall.imp (.and (.bit 0 3 1) (.bit 0 2 0))
         (VpSmall.iff (.bit 2 3 2) (.bit 4 1 0))))))))))))

def initialMapCode : VpSmall 0 4 := .exR (.exO initialMapBodyCode)

set_predicate InitialRaw / initialRaw_m (η H D E C G t) in M :=
  ⟪rd_entry0_sat_l(t,t,C)∧
    (∀ x∈η,∀ y∈η,rd_entry0_sat_l(x,y,H)→
      rd_entry0_sat_l(x,x,D)∧rd_entry0_sat_l(y,y,C)∧rd_entry0_sat_l(y,t,G))∧
    (∀ x∈η,rd_entry0_sat_l(x,x,D)→∃ y∈η,rd_entry0_sat_l(x,y,H))∧
    (∀ x∈η,∀ y∈η,∀ z∈η,rd_entry0_sat_l(x,y,H)∧rd_entry0_sat_l(x,z,H)→
      Formula.satisfies_extensionalEq_iff_eq(y,z))∧
    (∀ x∈η,∀ y∈η,∀ z∈η,rd_entry0_sat_l(x,z,H)∧rd_entry0_sat_l(y,z,H)→
      Formula.satisfies_extensionalEq_iff_eq(x,y))∧
    (∀ y∈η,rd_entry0_sat_l(y,y,C)∧rd_entry0_sat_l(y,t,G)→∃ x∈η,rd_entry0_sat_l(x,y,H))∧
    ∀ x∈η,∀ y∈η,∀ u∈η,∀ v∈η,rd_entry0_sat_l(x,u,H)∧rd_entry0_sat_l(y,v,H)→
      (rd_entry0_sat_l(x,y,E)↔rd_entry0_sat_l(u,v,G))⟫

theorem initialBody_native {η X H D E C G t:M.Domain} :
    initialMapBodyCode.nativeTruth η X (fun i=>[t].get i) (fun i=>[H,D,E,C,G].get i)↔
      InitialRaw η H D E C G t := by
  simp only [initialMapBodyCode,vpAllO_read,vpImp_read,vpIff_read,VpSmall.nativeTruth,diagField]
  rfl

theorem initialRaw_exact {η P X H D E C G t B B':M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P) (HX:M.mem H X)
    (field:DiagField η D B) (field':DiagField η C B') (th:M.mem t η) :
    InitialRaw η H D E C G t↔InitialOrderMap B E B' G t H := by
  obtain ⟨bound,_⟩:=relation_members Z prod pow HX
  constructor
  · rintro ⟨td,side,total,un,inj,onto,law⟩
    refine ⟨(field' t).mpr ⟨th,td⟩,?_,?_,?_,?_,?_,?_⟩
    · intro x y xy
      obtain ⟨xh,yh⟩:=bound x y xy
      obtain ⟨xd,yd,yt⟩:=side x xh y yh xy
      exact ⟨(field x).mpr ⟨xh,xd⟩,(field' y).mpr ⟨yh,yd⟩,yt⟩
    · intro x xb
      obtain ⟨y,_,xy⟩:=total x ((field x).mp xb).1 ((field x).mp xb).2
      exact ⟨y,xy⟩
    · rintro x y z ⟨xy,xz⟩
      exact un x (bound x y xy).1 y (bound x y xy).2 z (bound x z xz).2 ⟨xy,xz⟩
    · rintro x y z ⟨xz,yz⟩
      exact inj x (bound x z xz).1 y (bound y z yz).1 z (bound x z xz).2 ⟨xz,yz⟩
    · intro y yb yt
      obtain ⟨x,_,xy⟩:=onto y ((field' y).mp yb).1 ⟨((field' y).mp yb).2,yt⟩
      exact ⟨x,xy⟩
    · rintro x y u v ⟨xu,yv⟩
      exact law x (bound x u xu).1 y (bound y v yv).1 u (bound x u xu).2 v (bound y v yv).2 ⟨xu,yv⟩
  · rintro ⟨tb,side,total,un,inj,onto,law⟩
    refine ⟨((field' t).mp tb).2,?_,?_,?_,?_,?_,?_⟩
    · intro x _ y _ xy
      obtain ⟨xb,yb,yt⟩:=side x y xy
      exact ⟨((field x).mp xb).2,((field' y).mp yb).2,yt⟩
    · intro x xh xd
      obtain ⟨y,xy⟩:=total x ((field x).mpr ⟨xh,xd⟩)
      exact ⟨y,(bound x y xy).2,xy⟩
    · exact fun x _ y _ z _ p=>un x y z p
    · exact fun x _ y _ z _ p=>inj x y z p
    · rintro y yh ⟨yd,yt⟩
      obtain ⟨x,xy⟩:=onto y ((field' y).mpr ⟨yh,yd⟩) yt
      exact ⟨x,(bound x y xy).1,xy⟩
    · exact fun x _ y _ u _ v _ p=>law x y u v p

theorem initialCode_exact {η P X D E C G B B':M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (field:DiagField η D B) (field':DiagField η C B') :
    initialMapCode.nativeTruth η X Fin.elim0 (fun i=>[D,E,C,G].get i)↔
      ∃ t H,M.mem H X∧InitialOrderMap B E B' G t H := by
  change (∃ H,M.mem H X∧∃ t,M.mem t η∧initialMapBodyCode.nativeTruth η X (Fin.cases t Fin.elim0)
      (Fin.cases H (fun i:Fin 4=>[D,E,C,G].get i)))↔_
  have read H t (HX:M.mem H X) (th:M.mem t η):
      initialMapBodyCode.nativeTruth η X (Fin.cases t Fin.elim0)
      (Fin.cases H (fun i:Fin 4=>[D,E,C,G].get i))↔InitialOrderMap B E B' G t H := by
    have e:Fin.cases H (fun i:Fin 4=>[D,E,C,G].get i)=(fun i:Fin 5=>[H,D,E,C,G].get i):=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
    have e':Fin.cases t Fin.elim0=(fun i:Fin 1=>[t].get i):=funext (Fin.cases rfl (fun i=>i.elim0))
    rw [e,e']
    exact initialBody_native.trans (initialRaw_exact Z prod pow HX field field' th)
  exact ⟨fun ⟨H,HX,t,th,raw⟩=>⟨t,H,HX,(read H t HX th).mp raw⟩,fun ⟨t,H,HX,iso⟩=>by
    have th:=((field' t).mp iso.1).1
    exact ⟨H,HX,t,th,(read H t HX th).mpr iso⟩⟩

#print axioms initialBody_native
#print axioms initialCode_exact
end UltimateL.RouteUniform
