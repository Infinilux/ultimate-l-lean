import ColumnZhuLowBorn

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 2800000

set_predicate ZhuRestriction / zhu_restriction_m (c d n) in M satisfies zhu_restriction_read :=
  ⟪(∀ p∈c,p∈d∧∃ i∈n,∃ a∈p,∃ s∈a,kpair0_sat_l(p,i,s))∧
    (∀ p∈d,(∃ i∈n,∃ a∈p,∃ s∈a,kpair0_sat_l(p,i,s))→p∈c)⟫

theorem zhu_restriction_delta {n} (c d n0 : Term n) : (zhu_restriction_m c d n0).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))))
    (.forallMem _ (.imp (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (.mem ..)))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem zhu_restriction_iff {c d n : M.Domain} (_df : M.IsSetRelation I d) :
    ZhuRestriction c d n↔M.IsRestrictionOf I c d n := by
  have unpack {p i s} (pp : KPair_d M p i s) : ∃ a,M.mem a p∧M.mem s a := by
    obtain ⟨a,b,_ha,hb,pa⟩ := pp
    -- The doubleton component is an actual member of the Kuratowski pair.
    exact ⟨b,(pa b).mpr (.inr rfl),(hb s).mpr (.inr rfl)⟩
  constructor
  · intro h
    refine ⟨fun p hp=>by
      obtain ⟨pd,i,iw,a,ap,s,sa,pp⟩ := h.1 p hp
      exact ⟨i,s,pp⟩,?_⟩
    intro i s
    constructor
    · rintro ⟨p,pp,pc⟩
      obtain ⟨pd,i',iw,a,ap,s',sa,pp'⟩ := h.1 p pc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pp'
      exact ⟨iw,p,pp,pd⟩
    · rintro ⟨iw,p,pp,pd⟩
      obtain ⟨a,ap,sa⟩ := unpack pp
      exact ⟨p,pp,h.2 p pd ⟨i,iw,a,ap,s,sa,pp⟩⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro p pc
      obtain ⟨i,s,pp⟩ := h.1 p pc
      obtain ⟨iw,q,qp,qd⟩ := (h.2 i s).mp ⟨p,pp,pc⟩
      obtain ⟨a,ap,sa⟩ := unpack pp
      exact ⟨(kpair_unique_l M Z.1 qp pp) ▸ qd,i,iw,a,ap,s,sa,pp⟩
    · intro p pd hh
      obtain ⟨i,iw,a,ap,s,sa,pp⟩ := hh
      obtain ⟨q,qp,qc⟩ := (h.2 i s).mpr ⟨iw,p,pp,pd⟩
      exact (kpair_unique_l M Z.1 qp pp) ▸ qc

/-- Bounded finite-product order read with both coordinates restricted
to the actual pair graph. This is equivalent to original Fp_le for
true relation graphs, so the hull collapse preserves the order. -/
set_predicate ZhuPrefixLe / zhu_prefix_le_m (p q) in M satisfies zhu_prefix_le_read :=
  ⟪∀ v∈q,∃ a∈v,∃ i∈a,∃ b∈v,∃ s∈b,kpair0_sat_l(v,i,s) ∧
    ∃ u∈p,∃ c∈u,∃ t∈c,kpair0_sat_l(u,i,t) ∧ s⊆t⟫

theorem zhu_prefix_le_delta {n} (p q : Term n) : (zhu_prefix_le_m p q).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.atom ..))))))))))

theorem zhu_prefix_le_iff {p q : M.Domain} (qr : M.IsSetRelation I q) :
    ZhuPrefixLe p q↔Fp_le_d I p q := by
  have coords {v i s} (pp : KPair_d M v i s) :
      (∃ a,M.mem a v∧M.mem i a)∧∃ b,M.mem b v∧M.mem s b := by
    obtain ⟨a,b,_ha,hb,pa⟩ := pp
    exact ⟨⟨b,(pa b).mpr (.inr rfl),(hb i).mpr (.inl rfl)⟩,
      b,(pa b).mpr (.inr rfl),(hb s).mpr (.inr rfl)⟩
  constructor
  · intro h i s is
    obtain ⟨v,pp,vq⟩ := is
    obtain ⟨a,av,i',ia,b,bv,s',sb,pp',u,up,c,cu,t,tc,ut,st⟩ := h v vq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pp'
    exact ⟨t,⟨u,ut,up⟩,st⟩
  · intro h v vq
    obtain ⟨i,s,pp⟩ := qr v vq
    obtain ⟨t,⟨u,ut,up⟩,st⟩ := h i s ⟨v,pp,vq⟩
    obtain ⟨⟨a,av,ia⟩,b,bv,sb⟩ := coords pp
    obtain ⟨_,c,cu,tc⟩ := coords ut
    exact ⟨a,av,i,ia,b,bv,s,sb,pp,u,up,c,cu,t,tc,ut,st⟩

#print axioms zhu_restriction_iff
#print axioms zhu_prefix_le_iff
end UltimateL.RouteCol
