import AvgTreeDisagreeChoice

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem avg_pair_pick_read {w Y F l r j G H good p x I P Q s t T S:M.Domain}
    (gf:M.IsSetFunctionFromTo J G I P)(hf:M.IsSetFunctionFromTo J H I Q)
    (st:KPair_d M p s t)(gt:Rd_entry_d s T G)(hs:Rd_entry_d t S H)
    (a:AvgPairPick Z w Y F l r j G H good p x):
    M.mem s good∧M.mem t good∧AvgSyncPick Z w Y F l r j T S x:=by
  obtain ⟨s',sg,t',tg,T',S',st',gt',hs',pick⟩:=a
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M st st'
  obtain rfl:=gf.1.2 s T' T gt' gt
  obtain rfl:=hf.1.2 t S' S hs' hs
  exact ⟨sg,tg,pick⟩

/-- Actual disagreement witness function on ALL ordered pairs of stems.
    On good stems with distinct signed projection rows, the chosen real
    witnesses one of the two genuine opposite-sign intersections. The
    one shared ordinal-name map enforces canonical whole-branch choice,
    so no wellorder or choice of the stem space is used. -/
theorem avg_disagreement_selector {w Ω R Q W I C P₀ P₁ G H good z:M.Domain}
    (real:Baire_d J w R)(oΩ:M.IsOrdinal Ω)
    (qp:M.IsCartesianProduct J Q w Ω)(ws:Fseq_space_d J w Q W)
    (_prod:M.IsCartesianProduct J C I I)
    (gf:M.IsSetFunctionFromTo J G I P₀)(hf:M.IsSetFunctionFromTo J H I P₁)
    (gtrees:∀s T,Rd_entry_d s T G→Tree_d W T)
    (htrees:∀s T,Rd_entry_d s T H→Tree_d W T)(zr:M.mem z R):
    ∃V,M.IsSetFunctionFromTo J V C R∧
      ∀s t p x T S T' S',KPair_d M p s t→Rd_entry_d p x V→
        M.mem s good→M.mem t good→
        Rd_entry_d s T G→Rd_entry_d s S H→Rd_entry_d t T' G→Rd_entry_d t S' H→
        (∃y,M.mem y R∧
          ((Tp_projection_d J w w Q W T y∧Tp_projection_d J w w Q W S' y)∨
           (Tp_projection_d J w w Q W S y∧Tp_projection_d J w w Q W T' y)))→
        ((Tp_projection_d J w w Q W T x∧Tp_projection_d J w w Q W S' x)∨
         (Tp_projection_d J w w Q W S x∧Tp_projection_d J w w Q W T' x)):=by
  obtain ⟨P,pp⟩:=ZF.exists_cartesianProduct Z J Ω Ω
  obtain ⟨Y,yp⟩:=ZF.exists_cartesianProduct Z J w P
  obtain ⟨F,fs⟩:=ZF.fseq_space_exists_l J Z real.1 Y
  obtain ⟨l,lf,lr⟩:=avg_sync_mapL Z pp yp qp
  obtain ⟨r,rf,rr⟩:=avg_sync_mapR Z pp yp qp
  obtain ⟨η,f,oη,fi⟩:=avg_ordinal_product_injection Z oΩ oΩ pp
  obtain ⟨Y',yp'⟩:=ZF.exists_cartesianProduct Z J w η
  obtain ⟨e,ei⟩:=exists_coord_inj Z yp yp' fi
  obtain ⟨Δ,k,oΔ,ki⟩:=avg_ordinal_product_injection Z (real.1.isOrdinal K) oη yp'
  obtain ⟨j,ji⟩:=ZF.exists_compositionInjection Z J ei.inj ki
  have spec T S (tt:Tree_d W T)(st:Tree_d W S):=
    avg_sync_pick_spec Z real oΔ pp yp qp fs ws lf rf lr rr ji tt st
  have bound {G' H' x p:M.Domain}
      (gt:∀s T,Rd_entry_d s T G'→Tree_d W T)
      (ht:∀s T,Rd_entry_d s T H'→Tree_d W T)
      (a:AvgPairPick Z w Y F l r j G' H' good p x):M.mem x R:=by
    obtain ⟨s,sg,t,tg,T,S,st,sT,tS,pick⟩:=a
    exact ((spec T S (gt s T sT) (ht t S tS)).1 x pick).1
  have bound' p x (a:AvgPairSelect Z w Y F l r j G H good p x z):M.mem x R:=by
    rcases a with a|⟨_,a⟩|⟨eq,_,_⟩
    · exact bound gtrees htrees a
    · exact bound htrees gtrees a
    · exact (Z.1.eq_of_same_members x z eq).symm ▸ zr
  have total p (pc:M.mem p C):∃x,M.mem x R∧AvgPairSelect Z w Y F l r j G H good p x z:=by
    obtain ⟨x,a⟩:=avg_pair_select_exists Z w Y F l r j G H good p z
    exact ⟨x,bound' p x a,a⟩
  obtainₛ (point) V,vf,vr:=⟪p∈C ↦ x∈R | AvgPairSelect(w,Y,F,l,r,j,G,H,good,p,x,z)⟫ using J
  case unique=>
    intro p pc x y a b
    exact avg_pair_select_unique Z real.1 oΔ ji gf hf a b
  refine ⟨V,vf,?_⟩
  intro s t p x T S T' S' st px sg tg sT sS tT tS diff
  have a:AvgPairSelect Z w Y F l r j G H good p x z:=((vr p x).mp px).2
  rcases a with a|⟨no,a⟩|⟨eq,no,no'⟩
  · have pick:=(avg_pair_pick_read Z gf hf st sT tS a).2.2
    exact .inl (((spec T S' (gtrees s T sT) (htrees t S' tS)).1 x pick).2)
  · have pick:=(avg_pair_pick_read Z hf gf st sS tT a).2.2
    exact .inr (((spec S T' (htrees s S sS) (gtrees t T' tT)).1 x pick).2)
  · obtain ⟨y,yr,d|d⟩:=diff
    · obtain ⟨u,pick⟩:=((spec T S' (gtrees s T sT) (htrees t S' tS)).2).mpr ⟨y,yr,d⟩
      exact (no ⟨u,s,sg,t,tg,T,S',st,sT,tS,pick⟩).elim
    · obtain ⟨u,pick⟩:=((spec S T' (htrees s S sS) (gtrees t T' tT)).2).mpr ⟨y,yr,d⟩
      exact (no' ⟨u,s,sg,t,tg,S,T',st,sS,tT,pick⟩).elim

#print axioms avg_pair_pick_read
#print axioms avg_disagreement_selector
end UltimateL.RouteCol.AvgTree
