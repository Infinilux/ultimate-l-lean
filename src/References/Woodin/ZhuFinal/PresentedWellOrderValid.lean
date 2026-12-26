import PresentedWellOrderCode
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate DiagField / diagField_m (η D B) in M :=
  ⟪∀ x,x∈B↔x∈η∧rd_entry0_sat_l(x,x,D)⟫

def linearCode : VpSmall 0 2 :=
 .and
 (.allO (.allO (VpSmall.imp (.bit 1 1 0) (.and (diagField 0 1) (diagField 0 0)))))
 (.and
 (.allO (.neg (.bit 1 0 0)))
 (.and
 (.allO (.allO (.allO (VpSmall.imp (.and (.bit 1 2 1) (.bit 1 1 0)) (.bit 1 2 0)))))
 (.allO (.allO (VpSmall.imp (.and (diagField 0 1) (diagField 0 0))
   (VpSmall.or (.eq 1 0) (VpSmall.or (.bit 1 1 0) (.bit 1 0 1))))))))

def wellOrderCode : VpSmall 0 2 := .and linearCode graphWF

set_predicate LinearCodeRaw / linearCodeRaw_m (η D E) in M :=
  ⟪(∀ x∈η,∀ y∈η,rd_entry0_sat_l(x,y,E)→rd_entry0_sat_l(x,x,D)∧rd_entry0_sat_l(y,y,D))∧
    (∀ x∈η,¬rd_entry0_sat_l(x,x,E))∧
    (∀ x∈η,∀ y∈η,∀ z∈η,rd_entry0_sat_l(x,y,E)∧rd_entry0_sat_l(y,z,E)→rd_entry0_sat_l(x,z,E))∧
    (∀ x∈η,∀ y∈η,rd_entry0_sat_l(x,x,D)∧rd_entry0_sat_l(y,y,D)→
      Formula.satisfies_extensionalEq_iff_eq(x,y)∨rd_entry0_sat_l(x,y,E)∨rd_entry0_sat_l(y,x,E))⟫

set_predicate WellCodeRaw / wellCodeRaw_m (η X D E) in M :=
  ⟪LinearCodeRaw(η,D,E)∧GraphMinRaw(η,X,D,E)⟫

theorem linearCode_native {η X D E:M.Domain} :
    linearCode.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)↔LinearCodeRaw η D E := by
  simp only [linearCode,vpAllO_read,vpImp_read,vpOr_read,VpSmall.nativeTruth,diagField]
  rfl

theorem wellOrderCode_native {η X D E:M.Domain} :
    wellOrderCode.nativeTruth η X Fin.elim0 (fun i=>[D,E].get i)↔WellCodeRaw η X D E :=
  and_congr linearCode_native graphWF_native

theorem relation_members {η P X E:M.Domain} (prod:M.IsCartesianProduct J P η η)
    (pow:M.IsPowerSetOf X P) (ex:M.mem E X) :
    (∀ x y,Rd_entry_d x y E→M.mem x η∧M.mem y η)∧M.IsSetRelation J E := by
  constructor
  · rintro x y ⟨p,xy,pe⟩
    obtain ⟨a,ah,b,bh,ab⟩:=(prod p).mp ((pow E).mp ex p pe)
    obtain ⟨rfl,rfl⟩:=J.injective xy ab
    exact ⟨ah,bh⟩
  · intro p pe
    obtain ⟨a,_,b,_,ab⟩:=(prod p).mp ((pow E).mp ex p pe)
    exact ⟨a,b,ab⟩

include Z in
theorem diag_field_exists (η D:M.Domain):∃ B,DiagField η D B := by
  obtainₛ B,br:=⟪x∈η | rd_entry0_sat_l(x,x,D)⟫ using J
  exact ⟨B,br⟩

/-- Native wellorder check with exact field and strict binary graph. -/
theorem wellCode_exact {η P X D E B:M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (ex:M.mem E X) (field:DiagField η D B) :
    WellCodeRaw η X D E↔M.IsSetCodedWellOrder J E B ∧
      ∀ x y,Rd_entry_d x y E→M.mem x B∧M.mem y B := by
  obtain ⟨bound,rel⟩:=relation_members Z prod pow ex
  have edgeOK (h:LinearCodeRaw η D E) x y (xy:Rd_entry_d x y E) : M.mem x B∧M.mem y B := by
    obtain ⟨xh,yh⟩:=bound x y xy
    obtain ⟨xd,yd⟩:=h.1 x xh y yh xy
    exact ⟨(field x).mpr ⟨xh,xd⟩,(field y).mpr ⟨yh,yd⟩⟩
  have wf (h:∀x y,Rd_entry_d x y E→M.mem x B∧M.mem y B) :=
    graphWF_exact Z prod pow field (L:=E) (fun x y=>⟨fun xy=>⟨(h x y xy).1,(h x y xy).2,xy⟩,fun p=>p.2.2⟩)
  constructor
  · rintro ⟨h,g⟩
    have lin:M.IsSetCodedLinearOrder J E B :=
      ⟨rel,⟨fun x xb=>h.2.1 x ((field x).mp xb).1,
        fun x xb y yb z zb xy yz=>h.2.2.1 x ((field x).mp xb).1 y ((field y).mp yb).1 z ((field z).mp zb).1 ⟨xy,yz⟩⟩,
        fun x xb y yb=>(h.2.2.2 x ((field x).mp xb).1 y ((field y).mp yb).1 ⟨((field x).mp xb).2,((field y).mp yb).2⟩).elim (fun e=>.inl (e▸fun _=>Iff.rfl)) Or.inr⟩
    refine ⟨⟨lin,?_⟩,edgeOK h⟩
    intro A sub ne
    obtain ⟨x,xa,min⟩:=(wf (edgeOK h)).mp g A sub ne
    exact ⟨x,xa,fun y ya=>(lin.2.2 x (sub x xa) y (sub y ya)).elim Or.inl
      (fun r=>r.elim (fun e=>Or.inr e) (fun e=>(min y ya e).elim))⟩
  · rintro ⟨well,ed⟩
    have lin:=well.linear
    refine ⟨⟨fun x _ y _ xy=>⟨((field x).mp ((ed x y xy).1)).2,((field y).mp ((ed x y xy).2)).2⟩,
      fun x _ xx=>lin.2.1.1 x ((ed x x xx).1) xx,
      fun x _ y _ z _ ⟨xy,yz⟩=>lin.2.1.2 x (ed x y xy).1 y (ed x y xy).2 z (ed y z yz).2 xy yz,
      fun x xh y yh ⟨xd,yd⟩=>(lin.2.2 x ((field x).mpr ⟨xh,xd⟩) y ((field y).mpr ⟨yh,yd⟩)).elim (fun e=>.inl (Z.1.eq_of_same_members _ _ e)) Or.inr⟩,(wf ed).mpr ?_⟩
    intro A sub ne
    obtain ⟨x,xa,least⟩:=well.least A sub ne
    refine ⟨x,xa,fun y ya yx=>?_⟩
    rcases least y ya with eq|xy
    · exact lin.2.1.1 x (sub x xa) ((Z.1.eq_of_same_members x y eq).symm ▸ yx)
    · exact lin.2.1.1 x (sub x xa) (lin.2.1.2 x (sub x xa) y (sub y ya) x (sub x xa) xy yx)

#print axioms wellOrderCode_native
#print axioms wellCode_exact
end UltimateL.RouteUniform
