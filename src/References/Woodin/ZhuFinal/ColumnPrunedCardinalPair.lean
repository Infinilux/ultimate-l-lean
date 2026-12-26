import UBOrdinalPacketEncode
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication
import YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Card.Properties.Basic

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- Closure of the actual canonical ordinal pair code below an actual
infinite cardinal, including singular cardinals. -/
theorem pruned_cardinal_pair_closed {w k a b c:M.Domain} (hw:M.IsOmega w)
    (inf:M.IsInfiniteCardinal J w k) (ak:M.mem a k) (bk:M.mem b k)
    (code:Oc_pair_d J a b c):M.mem c k := by
  have kw:=inf.1.1
  have wc:=ZF.omega_cardinal_l J Z hw
  have lim:=ZF.infiniteCardinal_isLimitOrdinal Z J hw wc inf
  obtain ⟨m,hm⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 kw ak bk
  have mk:=hm.mem ak bk
  obtain ⟨n,sn⟩:= KP.exists_successor K m
  have nk : M.mem n k := by
    obtain ⟨l,lk,ml⟩:=lim.2.2 m mk
    have le:M.MemberSubset n l:=by
      intro x xn
      rcases (sn x).mp xn with xm|eq
      · exact (kw.mem lk).transitive _ ml _ xm
      · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ml
    rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (kw.mem mk) sn) (kw.mem lk) with eq|lt|gt
    · exact eq.symm▸lk
    · exact kw.transitive _ lk _ lt
    · exact (KP.mem_irrefl_d K _ (le _ gt)).elim
  have on:=kw.mem nk
  have an:M.mem a n:=(sn a).mpr (hm.left_mem_or_eq.imp_right (fun eq=>fun x=>by rw [eq]))
  have bn:M.mem b n:=(sn b).mpr (hm.right_mem_or_eq.imp_right (fun eq=>fun x=>by rw [eq]))
  obtain ⟨X,prod⟩:=ZF.exists_cartesianProduct Z J n n
  obtain ⟨R,rel,well⟩:=ZF.exists_canonicalOrdinalPairWellOrder Z J on prod
  obtain ⟨γ,typ,_⟩:=ZF.wellOrderType_existsUnique Z J well
  have og:=typ.isOrdinal Z J well
  have bd :∃ u,M.mem u k∧M.CardinalLessOrEqual J X u := by
    rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) kw with eq|lt|gt
    · exact ZF.cartesianSquare_bounded_in_omega Z J hw (eq.symm▸nk) prod |>.imp (fun u h=>⟨eq▸h.1,h.2⟩)
    · -- An ordinal-square injection may use the actual smaller cardinal
      -- of n; no choice over all smaller squares.
      obtain ⟨v,card,_⟩:=ZF.ordinalCardinal_existsUnique Z J on
      have vk:M.mem v k:=by
        rcases KP.ordinal_trichotomy_l K card.1.1 on with eq'|vn|nv
        · exact eq'.symm▸nk
        · exact kw.transitive _ nk _ vn
        · exact (card.1.2 n nv (card.2.symm Z J)).elim
      rcases KP.ordinal_trichotomy_l K card.1.1 (hw.isOrdinal K) with eq'|vw|wv
      · have vi:M.IsInfiniteCardinal J w v:=⟨card.1,ZF.exists_inclusionInjection Z J (eq'▸fun _ h=>h)⟩
        exact ⟨v,vk,ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z J card prod (ZF.infiniteCardinal_selfMultiplication Z J hw wc vi)⟩
      · obtain ⟨Y,pY⟩:=ZF.exists_cartesianProduct Z J v v
        obtain ⟨j,jw,ji⟩:=ZF.cartesianSquare_bounded_in_omega Z J hw vw pY
        obtain ⟨H,Hb⟩:=card.2
        obtain ⟨G,Gb⟩:=ZF.equinumerous_cartesianProduct Z J pY prod Hb Hb
        obtain ⟨F,Fb⟩:=ZF.exists_inverseBijection Z J Gb
        obtain ⟨J',Jb⟩:=ji
        exact ⟨j,kw.transitive _ lt _ jw,ZF.exists_compositionInjection Z J Fb.1 Jb⟩
      · have vi:M.IsInfiniteCardinal J w v:=⟨card.1,ZF.exists_inclusionInjection Z J (card.1.1.transitive.memberSubset wv)⟩
        exact ⟨v,vk,ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z J card prod (ZF.infiniteCardinal_selfMultiplication Z J hw wc vi)⟩
    · exact (ZF.cardinal_not_le_member_l J Z wc gt inf.2).elim
  obtain ⟨u,uk,⟨F,fi⟩⟩:=bd
  obtain ⟨G,gb⟩:=typ.equinumerous Z J well
  obtain ⟨H,hi⟩:=ZF.exists_inverseBijection Z J gb
  have gu:=ZF.exists_compositionInjection Z J hi.1 fi
  have gk:M.mem γ k:=by
    rcases KP.ordinal_trichotomy_l K og kw with eq|lt|gt
    · exact (ZF.cardinal_not_le_member_l J Z inf.1 uk (eq▸gu)).elim
    · exact lt
    · obtain ⟨I,ii⟩:=ZF.exists_inclusionInjection Z J (og.transitive.memberSubset gt)
      obtain ⟨P,pi⟩:=gu
      exact (ZF.cardinal_not_le_member_l J Z inf.1 uk (ZF.exists_compositionInjection Z J ii pi)).elim
  obtain ⟨s,p,pp,cp⟩:=code
  have px:M.mem p X:=(prod p).mpr ⟨a,an,b,bn,pp⟩
  obtain ⟨T,coll,rng⟩:=typ
  exact kw.transitive _ gk _ ((rng c).mpr ⟨p,oc_at_function_l J Z on rel coll px cp⟩)

#print axioms pruned_cardinal_pair_closed
end UltimateL.RouteCol
