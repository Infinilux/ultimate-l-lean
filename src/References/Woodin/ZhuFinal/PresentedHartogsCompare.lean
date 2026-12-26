import PresentedHartogsRank
import ColumnPresentedGraphRename
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000
attribute [local irreducible] wellOrderCode initialMapCode

def hartogsLessCode : VpSmall 0 4 :=
  .and (wellOrderCode.rename Fin.elim0 (fun i=>[2,3].get i))
    (VpSmall.or
      (.and (wellOrderCode.rename Fin.elim0 (fun i=>[0,1].get i)) initialMapCode)
      (.and (.neg (wellOrderCode.rename Fin.elim0 (fun i=>[0,1].get i))) (.exO (diagField 2 0))))

theorem hartogsLessCode_native {η P X D E C G B B':M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (field:DiagField η D B) (field':DiagField η C B') :
    hartogsLessCode.nativeTruth η X Fin.elim0 (fun i=>[D,E,C,G].get i)↔
      WellCodeRaw η X C G∧
        ((WellCodeRaw η X D E∧∃t H,M.mem H X∧InitialOrderMap B E B' G t H)∨
          (¬WellCodeRaw η X D E∧∃i,M.mem i B')) := by
  let env:Fin 4→M.Domain:=fun i=>[D,E,C,G].get i
  have wl: (wellOrderCode.rename Fin.elim0 (fun i=>[0,1].get i)).nativeTruth η X Fin.elim0 env↔
      WellCodeRaw η X D E := by
    refine (vp_small_rename_native ..).trans ?_
    have eq:env∘(fun i:Fin 2=>[0,1].get i)=(fun i:Fin 2=>[D,E].get i):=
      funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
    rw [eq]
    exact wellOrderCode_native
  have wr: (wellOrderCode.rename Fin.elim0 (fun i=>[2,3].get i)).nativeTruth η X Fin.elim0 env↔
      WellCodeRaw η X C G := by
    refine (vp_small_rename_native ..).trans ?_
    have eq:env∘(fun i:Fin 2=>[2,3].get i)=(fun i:Fin 2=>[C,G].get i):=
      funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
    rw [eq]
    exact wellOrderCode_native
  change (_∧(VpSmall.or _ _).nativeTruth η X Fin.elim0 env)↔_
  refine and_congr wr ((vpOr_read ..).trans ?_)
  exact or_congr (and_congr wl (initialCode_exact Z prod pow field field'))
    (and_congr (not_congr wl) (exists_congr field' |>.symm))

/-- Relation-coded strict comparison is correct for actual
rank outputs, with exactly the invalid-code zero convention. -/
theorem hartogsLessCode_read {η P X D E C G z a b:M.Domain}
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (_ex:M.mem E X) (_gx:M.mem G X) (ze:∀x,¬M.mem x z)
    (one:WellCodeType Z η X D E a∨(a=z∧¬WellCodeRaw η X D E))
    (two:WellCodeType Z η X C G b∨(b=z∧¬WellCodeRaw η X C G)):
    hartogsLessCode.nativeTruth η X Fin.elim0 (fun i=>[D,E,C,G].get i)↔M.mem a b := by
  obtain ⟨B,field⟩:=diag_field_exists Z η D
  obtain ⟨B',field'⟩:=diag_field_exists Z η C
  have read:=hartogsLessCode_native Z (E:=E) (G:=G) prod pow field field'
  have iso {t H} (rel:M.IsSetRelation J H) (i:InitialOrderMap B E B' G t H):M.mem H X := by
    apply (pow H).mpr
    intro p ph
    obtain ⟨x,y,xy⟩:=rel p ph
    obtain ⟨xb,yb,_⟩:=i.2.1 x y ⟨p,xy,ph⟩
    exact (prod p).mpr ⟨x,((field x).mp xb).1,y,((field' y).mp yb).1,xy⟩
  refine read.trans ?_
  rcases two with two|⟨rfl,no⟩
  · obtain ⟨good',C',F',cf',cr⟩:=two
    have eq:C'=B':=Z.1.eq_of_same_members _ _ fun i=>(cf' i).trans (field' i).symm
    subst C'
    have s:=(native_order_rank_read Z).mp cr
    rcases one with one|⟨rfl,no⟩
    · obtain ⟨good,C,F,cf,rr⟩:=one
      have eq:C=B:=Z.1.eq_of_same_members _ _ fun i=>(cf i).trans (field i).symm
      subst C
      have r:=(native_order_rank_read Z).mp rr
      have cmp:=rank_initial_map Z r s
      exact ⟨fun ⟨_,h⟩=>h.elim (fun ⟨_,t,H,HX,hi⟩=>cmp.mpr
        ⟨t,H,(relation_members Z prod pow HX).2,hi⟩) (fun h=>(h.1 good).elim),
        fun ab=>by obtain ⟨t,H,rel,h⟩:=cmp.mp ab; exact ⟨good',.inl ⟨good,t,H,iso rel h,h⟩⟩⟩
    · have nonempty:(∃i,M.mem i B')↔M.mem a b := by
        constructor
        · rintro ⟨i,ib⟩
          obtain ⟨j,jb,ij⟩:=s.bij.1.1.2.2 i ib
          rcases KP.ordinal_trichotomy_l K (Structure.IsOrdinal.of_no_members ze) (s.ordinal.mem jb) with eq|lt|gt
          · exact eq.symm ▸ jb
          · exact s.ordinal.transitive j jb a lt
          · exact (ze j gt).elim
        · intro zb
          obtain ⟨i,ib,iz⟩:=s.bij.2 a zb
          exact ⟨i,ib⟩
      exact ⟨fun ⟨_,h⟩=>h.elim (fun h=>(no h.1).elim) (fun h=>nonempty.mp h.2),
        fun zb=>⟨good',.inr ⟨no,nonempty.mpr zb⟩⟩⟩
  · exact ⟨fun h=>(no h.1).elim,fun az=>(ze a az).elim⟩

#print axioms hartogsLessCode_read
end UltimateL.RouteUniform
