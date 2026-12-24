import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals
import YesMetaZFC.SetTheory.Stationary.FullHeightBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! Fixed alphabet for Steel's scale source: an inaccessible ordinal
strictly above the actual countable stationary tower height is fixed.
This uses bounded representatives and the genuine countable-tower
height estimate, not a full-tower fixed-condition hypothesis. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include C in
private theorem regular_between {w a m : M.Domain}
    (hw : M.IsOmega w) (wa : M.mem w a) (am : M.mem a m)
    (om : M.IsOrdinal m) (strong : M.IsStrongLimitCardinal I m) :
    ∃ k, M.mem a k ∧ M.mem k m ∧ M.IsRegularCardinal I k := by
  have oa := om.mem am
  obtain ⟨id,hi⟩ := ZF.exists_identityBijection Z I a
  obtain ⟨μ,F,card,bj⟩ := ZF.bounded_cardinal_l I Z oa ⟨id,hi.1⟩
  obtain ⟨g,inv⟩ := ZF.exists_inverseBijection Z I bj
  have μm : M.mem μ m := by
    rcases KP.ordinal_trichotomy_l K card.1 om with h | h | h
    · exact False.elim (ZF.cardinal_not_le_member_l I Z strong.1 am ⟨F,h ▸ bj.1⟩)
    · exact h
    · obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset h)
      exact False.elim (ZF.cardinal_not_le_member_l I Z strong.1 am
        (ZF.exists_compositionInjection Z I hj bj.1))
  have inf : M.IsInfiniteCardinal I w μ := by
    obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I (oa.transitive.memberSubset wa)
    exact ⟨card,ZF.exists_compositionInjection Z I hj inv.1⟩
  obtain ⟨k,hart⟩ := ZF.exists_hartogsNumber Z I μ
  have ak := (hart.2 a oa).mpr ⟨g,inv.1⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z μ
  obtain ⟨i,ii⟩ := ZF.exists_identityBijection Z I μ
  obtain ⟨ν,νm,small⟩ := ZF.strong_power_bound_l I Z strong μm ⟨i,ii.1⟩ pow
  have no : ¬ M.CardinalLessOrEqual I ν μ := by
    rintro ⟨l,hl⟩
    obtain ⟨h,hP⟩ := small
    have cant := ZF.cardinalLess_powerSet Z I pow
    exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cant.1
      (ZF.exists_compositionInjection Z I hP hl))
  have km : M.mem k m := by
    rcases KP.ordinal_trichotomy_l K hart.1 (om.mem νm) with h | h | h
    · exact h.symm ▸ νm
    · exact om.transitive ν νm k h
    · exact False.elim (no ((hart.2 ν (om.mem νm)).mp h))
  exact ⟨k,ak,km,ZFC.hartogs_regular_l I C hw inf hart⟩

structure CheckedMap (M N : Structure.{u}) where
  map : M.Domain → N.Domain
  inj : Function.Injective map
  full : ∀ a y, N.mem y (map a) ↔ ∃ x, M.mem x a ∧ map x=y

theorem CheckedMap.mem {N : Structure.{u}} (e : CheckedMap M N) {x a : M.Domain} :
    N.mem (e.map x) (e.map a) ↔ M.mem x a := by
  constructor
  · intro h
    obtain ⟨z,za,eq⟩ := (e.full a _).mp h
    exact e.inj eq ▸ za
  · intro h
    exact (e.full a _).mpr ⟨x,h,rfl⟩

variable {w δ V P R : M.Domain} {J : M.Domain → Prop}
variable (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
variable (carrier : Ct_carrier_d I w V P)
variable (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
variable (generic : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order generic
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
variable (π : CheckedMap N E) (copies : ∀ p, Ct_copy_d C order generic e.map p (π.map p))

include C hw wd rank carrier order generic e ground π copies in
theorem countable_tower_inaccessible_fixed
    {m W : M.Domain} (δm : M.mem δ m)
    (wm : M.mem w m)
    (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (rW : V_d I m W) (above : M.mem w δ)
    {jm : N.Domain} (image : Ft_image_d Z order generic m jm) :
    π.map jm = e.map m := by
  have om := reg.isCardinal.1
  obtain ⟨_,_,lower⟩ := ct_ordinal_dominates_l C hw wd rank carrier order generic
    e.map e.inj e.full ground π.map π.inj π.full copies om image
  apply ZE.1.eq_of_same_members
  intro y
  refine ⟨?_,lower y⟩
  intro yj
  obtain ⟨p,pj,rfl⟩ := (π.full jm y).mp yj
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order generic image pj
  have rv := ((carrier r.condition).mp (generic.proper r.condition r.generic).1).1.1
  have rW' := ZF.v_mono_l I Z rank rW (om.transitive.memberSubset δm) r.condition rv
  obtain ⟨μ,μm,small⟩ := ZFC.inaccessible_member_small_l C hw wm reg strong rW rW'
  obtain ⟨b,bm,bfn⟩ := ZF.ord_range_bound_l I Z reg μm small fn
  obtain ⟨q,jb,pq⟩ := ft_representative_member_l Z order generic r bfn
  have below : N.mem p q := eq ▸ pq
  have max : ∃ a, M.mem a m ∧ M.mem w a ∧
      (a=b ∨ M.mem b a) ∧ (a=δ ∨ M.mem δ a) := by
    rcases KP.ordinal_trichotomy_l K (om.mem bm) (om.mem δm) with same | lt | gt
    · exact ⟨δ,δm,above,.inl same.symm,.inl rfl⟩
    · exact ⟨δ,δm,above,.inr lt,.inl rfl⟩
    · exact ⟨b,bm,(om.mem bm).transitive δ gt w above,.inl rfl,.inr gt⟩
  obtain ⟨a,am,wa,ba,δa⟩ := max
  obtain ⟨k,ak,km,rk⟩ := regular_between C hw wa am om strong
  have bk : M.mem b k := ba.elim (fun eq => eq ▸ ak)
    (fun lt => rk.isCardinal.1.transitive a ak b lt)
  have δk : M.mem δ k := δa.elim (fun eq => eq ▸ ak)
    (fun lt => rk.isCardinal.1.transitive a ak δ lt)
  obtain ⟨Y,rY⟩ := ZF.v_exists_l I Z rk.isCardinal.1
  obtain ⟨ν,νm,smallY⟩ := ZFC.inaccessible_level_small_l I C hw wm reg strong km rY
  have lim := ct_rank_height_bound_l C hw wd rank carrier order generic
    e.map e.inj e.full ground π.map π.inj π.full copies δk rk rY wm reg νm smallY
  have qm := lim.2 b bk q jb
  have eo := lim.1.isCardinal.1
  exact eo.transitive (π.map q) qm (π.map p) (π.mem.mpr below)

#print axioms regular_between
#print axioms countable_tower_inaccessible_fixed
end UltimateL.HODSeat.UBScaleSource
