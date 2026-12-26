import PresentedOrdinalWellCode
import UBRelativeDeltaBound
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate NativeOrderRank / nativeOrderRank_m (B E a F) in M using K,Z.1 :=
  ⟪KP.ord0_sat_l(a)∧sh_bijection_sat_l(F,B,a)∧∀ x y i j,
    rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)→
      (rd_entry0_sat_l(x,y,E)↔i∈j)⟫

theorem native_order_rank_read {B E a F:M.Domain} :
    NativeOrderRank Z B E a F↔OrderRank Z B E a F := by
  exact ⟨fun ⟨oa,bf,rd⟩=>⟨oa,bf,fun x y i j xi yj=>rd x y i j ⟨xi,yj⟩⟩,
    fun r=>⟨r.ordinal,r.bij,fun x y i j ⟨xi,yj⟩=>r.read x y i j xi yj⟩⟩

set_predicate WellCodeType / wellCodeType_m (η X D E a) in M using K,Z.1,Z :=
  ⟪WellCodeRaw(η,X,D,E)∧∃ B F,DiagField(η,D,B)∧NativeOrderRank(B,E,a,F)⟫

theorem wellcode_type_exists {η P X D E:M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P) (ex:M.mem E X)
    (valid:WellCodeRaw η X D E) :
    ∃ a,WellCodeType Z η X D E a := by
  obtain ⟨B,field⟩:=diag_field_exists Z η D
  obtain ⟨well,_⟩:=(wellCode_exact Z prod pow ex field).mp valid
  obtain ⟨a,otp,_⟩:=ZF.wellOrderType_existsUnique Z J well
  obtain ⟨F,rank⟩:=collapse_order_rank Z well otp
  exact ⟨a,valid,B,F,field,(native_order_rank_read Z).mpr rank⟩

theorem wellcode_type_unique {η X D E a b:M.Domain}
    (one:WellCodeType Z η X D E a) (two:WellCodeType Z η X D E b):a=b := by
  obtain ⟨_,B,F,field,r⟩:=one
  obtain ⟨_,B',G,field',s⟩:=two
  have eq:B'=B:=Z.1.eq_of_same_members _ _ fun x=>(field' x).trans (field x).symm
  subst B'
  exact order_rank_unique Z ((native_order_rank_read Z).mp r) ((native_order_rank_read Z).mp s)

theorem wellcode_type_bound {η X D E a h:M.Domain} (hart:M.IsHartogsNumber J h η)
    (r:WellCodeType Z η X D E a):M.mem a h := by
  obtain ⟨_,B,F,field,nr⟩:=r
  have rank:=(native_order_rank_read Z).mp nr
  obtain ⟨j,jb⟩:=ZF.exists_inverseBijection Z J rank.bij
  obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J (fun x xb=>((field x).mp xb).1)
  exact (hart.2 a rank.ordinal).mpr (ZF.exists_compositionInjection Z J jb.1 ii)

set_predicate HartogsCodeValue / hartogsCodeValue_m (w R η X L z p a) in M using Z,J,Z.1 :=
  ⟪∃ x∈R,∃ y∈R,GhSplit(w,p,x,y) ∧ ∃ D E,rd_entry0_sat_l(x,D,L)∧rd_entry0_sat_l(y,E,L)∧
    (WellCodeType(η,X,D,E,a)∨(Formula.satisfies_extensionalEq_iff_eq(a,z)∧¬WellCodeRaw(η,X,D,E)))⟫

theorem hartogs_value_function {w R η P X L h z:M.Domain} (real:Baire_d J w R)
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (lf:M.IsSetFunctionFromTo J L R X) (lo:M.IsSetSurjectiveOnto J L R X)
    (hart:M.IsHartogsNumber J h η) (ze:∀ x,¬M.mem x z) :
    ∃ F,M.IsSetFunctionFromTo J F R h∧M.IsSetSurjectiveOnto J F R h∧
      ∀ p a,Rd_entry_d p a F↔M.mem p R∧HartogsCodeValue Z w R η X L z p a := by
  have oz:=Structure.IsOrdinal.of_no_members ze
  have zh:M.mem z h := by
    obtain ⟨f,ff⟩:=ZF.exists_inclusionInjection Z J (source:=z) (target:=η) (fun x xz=>(ze x xz).elim)
    exact (hart.2 z oz).mpr ⟨f,ff⟩
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  have total p (pr:M.mem p R):∃ a,HartogsCodeValue Z w R η X L z p a := by
    have pf:=fn0_of_function_l K ((real.2 p).mp pr)
    have lr:M.mem (l p) R:=(real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf))
    have rr:M.mem (r p) R:=(real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))
    obtain ⟨D,dx,lD⟩:=lf.2.2 _ lr
    obtain ⟨E,ex,rE⟩:=lf.2.2 _ rr
    by_cases valid:WellCodeRaw η X D E
    · obtain ⟨a,h⟩:=wellcode_type_exists Z prod pow ex valid
      exact ⟨a,l p,lr,r p,rr,spl p pf,D,E,lD,rE,.inl h⟩
    · exact ⟨z,l p,lr,r p,rr,spl p pf,D,E,lD,rE,.inr ⟨rfl,valid⟩⟩
  have uniq p a b (va:HartogsCodeValue Z w R η X L z p a) (vb:HartogsCodeValue Z w R η X L z p b):a=b := by
    obtain ⟨x,xr,y,yr,sp,D,E,xD,yE,t⟩:=va
    obtain ⟨x',x'r,y',y'r,sp',D',E',xD',yE',t'⟩:=vb
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp sp'
    obtain rfl:=lf.1.2 _ _ _ xD xD'
    obtain rfl:=lf.1.2 _ _ _ yE yE'
    rcases t with t|t <;> rcases t' with t'|t'
    · exact wellcode_type_unique Z t t'
    · exact (t'.2 t.1).elim
    · exact (t.2 t'.1).elim
    · exact t.1.trans t'.1.symm
  have bound p a (v:HartogsCodeValue Z w R η X L z p a):M.mem a h := by
    obtain ⟨x,xr,y,yr,sp,D,E,xD,yE,t⟩:=v
    exact t.elim (wellcode_type_bound Z hart) (fun p=>p.1.symm ▸ zh)
  obtainₛ (point) F,ff,read:=⟪p∈R ↦ a∈h | HartogsCodeValue(w,R,η,X,L,z,p,a)⟫ using J
  refine ⟨F,ff,?_,read⟩
  intro a ah
  obtain ⟨D,E,B,G,dx,ex,field,valid,rank⟩:=ordinal_wellcode_exists Z prod pow hart ah
  obtain ⟨x,xr,xD⟩:=lo D dx
  obtain ⟨y,yr,yE⟩:=lo E ex
  obtain ⟨p,pr,sp⟩:=gh_split_pair Z real xr yr
  exact ⟨p,pr,(read p a).mpr ⟨pr,x,xr,y,yr,sp,D,E,xD,yE,.inl ⟨valid,B,G,field,(native_order_rank_read Z).mpr rank⟩⟩⟩

#print axioms wellcode_type_exists
#print axioms hartogs_value_function
end UltimateL.RouteUniform
