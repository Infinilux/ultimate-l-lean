import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import UltimateL_RelativeTrace

/-! A collapse bound guaranteed uncountable even *after* the first
small forcing. The old |B| itself can be finite. Instead take, in the
actual ground, the cardinal of the internal powerset of max(ω,|B|).
This uniform parameter is independent of the point chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
open UltimateL.Sealing
universe u
variable {N : Structure.{u}} (V : N.Models ZF)
local_alias "K" => ZF.modelsKP V
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate GhWideCapacity / ghWideCapacity_m (w B d) in N using J, V.1 :=
  ⟪∃ k m A, Formula.satisfies_isCardinalOf_iff(k,B) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(m,w) ∧ (Formula.satisfies_extensionalEq_iff_eq(k,w) ∨ k∈w)) ∨ (Formula.satisfies_extensionalEq_iff_eq(m,k) ∧ (Formula.satisfies_extensionalEq_iff_eq(w,k) ∨ w∈k))) ∧
    Formula.satisfies_isPowerSet_iff(A,m) ∧ Formula.satisfies_isCardinalOf_iff(d,A)⟫

theorem gh_wide_capacity_exists (C : N.Models ZFC) {w : N.Domain} (hw : N.IsOmega w) (B : N.Domain) :
    ∃ d, GhWideCapacity V w B d := by
  obtain ⟨k,hk⟩ := ZFC.cardinal_rep_l J C B
  have choose : ∃ m, (m=w ∧ (k=w ∨ N.mem k w)) ∨ (m=k ∧ (w=k ∨ N.mem w k)) := by
    rcases KP.ordinal_trichotomy_l K hk.1.1 (hw.isOrdinal K) with eq|lt|gt
    · exact ⟨w,.inl ⟨rfl,.inl eq⟩⟩
    · exact ⟨w,.inl ⟨rfl,.inr lt⟩⟩
    · exact ⟨k,.inr ⟨rfl,.inr gt⟩⟩
  obtain ⟨m,mm⟩ := choose
  obtain ⟨A,ap⟩ := ZF.exists_powerSet V m
  obtain ⟨d,dc⟩ := ZFC.cardinal_rep_l J C A
  exact ⟨d,k,m,A,hk,mm,ap,dc⟩

theorem gh_wide_capacity_above {w B d : N.Domain} (hw : N.IsOmega w) (cap : GhWideCapacity V w B d) :
    N.IsUncountableCardinal J w d ∧ ∃ m, N.mem m d ∧ N.CardinalLessOrEqual J B m := by
  obtain ⟨k,m,A,hk,mm,pow,hd⟩ := cap
  have details : N.IsOrdinal m ∧ (w=m ∨ N.mem w m) ∧ (k=m ∨ N.mem k m) := by
    rcases mm with ⟨rfl,le⟩ | ⟨rfl,le⟩
    · exact ⟨hw.isOrdinal K,.inl rfl,le⟩
    · exact ⟨hk.1.1,le,.inl rfl⟩
  obtain ⟨om,wm,km⟩ := details
  have sub {α β : N.Domain} (o : N.IsOrdinal β) (h : α=β ∨ N.mem α β) : N.MemberSubset α β :=
    fun a ha => h.elim (fun eq => eq ▸ ha) (fun lt => o.transitive α lt a ha)
  obtain ⟨_,ki⟩ := ZF.exists_inclusionInjection V J (sub om km)
  obtain ⟨b,bj⟩ := hk.2
  obtain ⟨_,bk⟩ := ZF.exists_inverseBijection V J bj
  obtain ⟨g,gd⟩ := hd.2
  obtain ⟨_,ag⟩ := ZF.exists_inverseBijection V J gd
  have cant := ZF.cardinalLess_powerSet V J pow
  have no (le : d=m ∨ N.mem d m) : False := by
    obtain ⟨_,di⟩ := ZF.exists_inclusionInjection V J (sub om le)
    exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual V J cant.1
      (ZF.exists_compositionInjection V J ag.1 di))
  have md : N.mem m d := by
    rcases KP.ordinal_trichotomy_l K om hd.1.1 with eq|lt|gt
    · exact (no (.inl eq.symm)).elim
    · exact lt
    · exact (no (.inr gt)).elim
  exact ⟨⟨hd.1,wm.elim (fun eq => eq.symm ▸ md) (fun lt => hd.1.1.transitive m md w lt)⟩,
    m,md,ZF.exists_compositionInjection V J bk.1 ki⟩

theorem gh_wide_capacity_preserved (C : N.Models ZFC)
    {w B O z d b : N.Domain} {G : N.Domain → Prop}
    (hw : N.IsOmega w) (cap : GhWideCapacity V w B d)
    (ord : Cond_order_d N B O z) (gen : Generic_d N B O z G) (bg : G b)
    (e : FullMap N (extension_l N V B O z G))
    (checked : ∀ a s, Check_d N b a s → Qval_d N B O z G s (e.map a)) :
    (extension_l N V B O z G).IsUncountableCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l ord V gen)))
      (e.map w) (e.map d) := by
  obtain ⟨uc,m,md,bm⟩ := gh_wide_capacity_above V hw cap
  exact ⟨small_cardinal_l ord C gen hw uc.2 md bm bg e.map e.inj e.full checked uc.1,e.mem.mpr uc.2⟩

#print axioms gh_wide_capacity_exists
#print axioms gh_wide_capacity_above
#print axioms gh_wide_capacity_preserved
end UltimateL.Intro.RankMarker
