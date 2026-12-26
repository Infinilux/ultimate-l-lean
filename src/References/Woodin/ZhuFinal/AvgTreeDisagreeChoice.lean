import AvgTreeSyncPick

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate AvgPairPick / avgPairPick_m (w Y F l r j G H good p x) in M using Z,J,Z.1 :=
  ⟪∃s∈good,∃t∈good,∃T S,kpair0_sat_l(p,s,t)∧rd_entry0_sat_l(s,T,G)∧
     rd_entry0_sat_l(t,S,H)∧AvgSyncPick(w,Y,F,l,r,j,T,S,x)⟫

/-- Prefer positive(s)/negative(t), otherwise the opposite orientation,
    and use the specified literal real only if there is no eligible
    disagreement. -/
set_predicate AvgPairSelect / avgPairSelect_m (w Y F l r j G H good p x z) in M using Z,J,Z.1 :=
  ⟪AvgPairPick(w,Y,F,l,r,j,G,H,good,p,x)∨
    ((¬∃u,AvgPairPick(w,Y,F,l,r,j,G,H,good,p,u))∧
      AvgPairPick(w,Y,F,l,r,j,H,G,good,p,x))∨
    (x=z∧(¬∃u,AvgPairPick(w,Y,F,l,r,j,G,H,good,p,u))∧
         (¬∃u,AvgPairPick(w,Y,F,l,r,j,H,G,good,p,u)))⟫

theorem avg_pair_pick_unique {w Y F l r j G H good p x y Δ I P Q:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Δ)(inj:M.IsSetInjectionFromTo J j Y Δ)
    (gf:M.IsSetFunctionFromTo J G I P)(hf:M.IsSetFunctionFromTo J H I Q)
    (a:AvgPairPick Z w Y F l r j G H good p x)
    (b:AvgPairPick Z w Y F l r j G H good p y):x=y:=by
  obtain ⟨s,sg,t,tg,T,S,st,sT,tS,pick⟩:=a
  obtain ⟨s',sg',t',tg',T',S',st',sT',tS',pick'⟩:=b
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M st st'
  obtain rfl:=gf.1.2 s T T' sT sT'
  obtain rfl:=hf.1.2 t S S' tS tS'
  exact avg_sync_pick_unique Z hw ord inj pick pick'

theorem avg_pair_select_unique {w Y F l r j G H good p x y z Δ I P Q:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Δ)(inj:M.IsSetInjectionFromTo J j Y Δ)
    (gf:M.IsSetFunctionFromTo J G I P)(hf:M.IsSetFunctionFromTo J H I Q)
    (a:AvgPairSelect Z w Y F l r j G H good p x z)
    (b:AvgPairSelect Z w Y F l r j G H good p y z):x=y:=by
  rcases a with a|⟨no,a⟩|⟨eq,no,no'⟩
  · rcases b with b|⟨no,b⟩|⟨eq,no,no'⟩
    · exact avg_pair_pick_unique Z hw ord inj gf hf a b
    · exact (no ⟨x,a⟩).elim
    · exact (no ⟨x,a⟩).elim
  · rcases b with b|⟨_,b⟩|⟨eq,_,no'⟩
    · exact (no ⟨y,b⟩).elim
    · exact avg_pair_pick_unique Z hw ord inj hf gf a b
    · exact (no' ⟨x,a⟩).elim
  · rcases b with b|⟨_,b⟩|⟨eq',_,_⟩
    · exact (no ⟨y,b⟩).elim
    · exact (no' ⟨y,b⟩).elim
    · exact (Z.1.eq_of_same_members x z eq).trans (Z.1.eq_of_same_members y z eq').symm

theorem avg_pair_select_exists (w Y F l r j G H good p z:M.Domain):
    ∃x,AvgPairSelect Z w Y F l r j G H good p x z:=by
  by_cases a:∃u,AvgPairPick Z w Y F l r j G H good p u
  · obtain ⟨x,pick⟩:=a
    exact ⟨x,.inl pick⟩
  by_cases b:∃u,AvgPairPick Z w Y F l r j H G good p u
  · obtain ⟨x,pick⟩:=b
    exact ⟨x,.inr (.inl ⟨a,pick⟩)⟩
  exact ⟨z,.inr (.inr ⟨fun _=>Iff.rfl,a,b⟩)⟩

#print axioms avg_pair_pick_unique
#print axioms avg_pair_select_unique
#print axioms avg_pair_select_exists
end UltimateL.RouteCol.AvgTree
