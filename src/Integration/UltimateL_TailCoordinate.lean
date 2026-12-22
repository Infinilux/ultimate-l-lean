import UltimateL_LevyOrdinaryTail
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # Absorbing coordinate of an ordinary Lévy tail -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ β K P U K₀ B S : M.Domain}

theorem tail_size (hw : M.IsOmega ω) (card : M.IsUncountableCardinal I ω κ)
    (succ : M.SuccessorOf β κ) (high : Levy Z ω β K P U) (tail : OrdinaryTail K₀ P B S) :
    M.CardinalLessOrEqual I B κ := by
  let zf := Z
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset card.2)⟩
  have self := ZF.exists_inclusionInjection Z I (show M.MemberSubset κ κ from fun _ h => h)
  have bound := ZF.infinite_insert_l I Z hw inf self (S := β) (a := κ) (fun x =>
    (succ x).trans (or_congr Iff.rfl ⟨fun h => Z.1.eq_of_same_members _ _ h,
      by rintro rfl; exact fun _ => Iff.rfl⟩))
  obtainₛ W,prod := ⟪K × β⟫ using I
  have cap := ZF.infinite_product_l I Z hw inf
    (ZF.infinite_product_l I Z hw inf bound inf.2 high.positions) bound prod
  obtain ⟨F,law,small⟩ := ZF.finite_family_space_l I Z hw inf cap
  have sub : M.MemberSubset B F := by
    intro p hp
    have fn := ((high.conditions p).mp ((tail.conditions p).mp hp).1).1
    refine (law p).mpr ⟨?_,fn.2⟩
    intro x hx
    obtain ⟨i,y,xy⟩ := fn.1.1.1 x hx
    have b := fn.1.2 i y ⟨x,xy,hx⟩
    exact (prod x).mpr ⟨i,b.1,y,b.2,xy⟩
  obtain ⟨_,f⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨_,g⟩ := small
  exact ZF.exists_compositionInjection Z I f g

set_predicate Cell / cell_m (κ n y p) in M :=
  ⟪∃ x, kpair0_sat_l(x,κ,n) ∧ rd_entry0_sat_l(x,y,p)⟫

theorem fresh_slot (hw : M.IsOmega ω) (κ : M.Domain) {p : M.Domain} (fn : Fn_d I ω K β p) :
    ∃ n, M.mem n ω ∧ ¬ ∃ y, Cell κ n y p := by
  let zf := Z
  apply Classical.byContradiction
  intro no
  obtainₛ (point) F,f,read := ⟪n ∈ ω ↦ v ∈ p | v ∈ p ∧
    ∃ x y, kpair0_sat_l(x,κ,n) ∧ kpair0_sat_l(v,x,y)⟫ using I
  case total =>
    intro n hn
    have yes : ∃ y, Cell κ n y p := Classical.byContradiction fun h => no ⟨n,hn,h⟩
    obtain ⟨y,x,k,v,pair,hv⟩ := yes
    exact ⟨v,hv,x,y,k,pair⟩
  case unique =>
    rintro n _ v u ⟨hv,x,y,k,pair⟩ ⟨hu,i,z,l,q⟩
    obtain rfl := kpair_unique_l M Z.1 k l
    obtain rfl := fn.1.1.2 x y z ⟨v,pair,hv⟩ ⟨u,q,hu⟩
    exact kpair_unique_l M Z.1 pair q
  have inj : M.IsSetInjectionFromTo I F ω p := by
    refine ⟨f,?_⟩
    intro n m v nv mv
    obtain ⟨_,_,x,y,k,h⟩ := (read _ _).mp nv
    obtain ⟨_,_,t,z,l,r⟩ := (read _ _).mp mv
    obtain ⟨rfl,_⟩ := kpair_injective_l M h r
    exact (kpair_injective_l M k l).2
  obtain ⟨n,hn,_,g⟩ := fn.2
  exact ZF.omega_not_le_finite_l I Z hw n hn (ZF.exists_compositionInjection Z I inj g)

variable (hw : M.IsOmega ω) (high : Levy Z ω β K P U) (tail : OrdinaryTail K₀ P B S)
    (kb : M.mem κ β) (outside : ∀ n x, KPair_d M x κ n → ¬ M.mem x K₀)

include hw high tail kb outside in
theorem fill_slot {p n y : M.Domain} (hp : M.mem p B) (hn : M.mem n ω)
    (hy : M.mem y κ) (oy : M.mem y β) (free : ¬ ∃ z, Cell κ n z p) :
    ∃ q, M.mem q B ∧ Entry_d M q p S ∧ Cell κ n y q := by
  obtain ⟨x,k⟩ := I.total κ n
  have hx := (high.positions x).mpr ⟨κ,kb,n,hn,k⟩
  obtain ⟨hP,disj⟩ := (tail.conditions _).mp hp
  obtain ⟨fn,val⟩ := (high.conditions p).mp hP
  have no : ¬ ∃ z, M.PairMember I x z p := fun ⟨z,h⟩ => free ⟨z,x,k,h⟩
  obtain ⟨q,v,vy,law,f,xy⟩ := ZF.pfn_insert_l I Z fn.1 hx oy no
  have hq : M.mem q B := by
    apply (tail.conditions _).mpr
    refine ⟨(high.conditions _).mpr ⟨⟨f,ZF.finite_insert_l I Z hw fn.2 law⟩,?_⟩,?_⟩
    · rintro i j ⟨u,ij,hu⟩
      rcases (law _).mp hu with old | rfl
      · exact val i j ⟨u,ij,old⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij vy
      exact ⟨κ,kb,n,hn,k,hy⟩
    · intro u hu front
      rcases (law _).mp hu with old | rfl
      · exact disj _ old front
      obtain ⟨z,hz,_,pair⟩ := front
      exact outside n x k ((kpair_injective_l M pair vy).1 ▸ hz)
  exact ⟨q,hq,(tail.order _ _).mpr ⟨hq,hp,fun u hu => (law _).mpr (.inl hu)⟩,x,k,xy⟩


include high tail in
theorem cell_bound {p n y : M.Domain} (hp : M.mem p B) (h : Cell κ n y p) :
    M.mem n ω ∧ M.mem y κ := by
  obtain ⟨x,k,edge⟩ := h
  obtain ⟨_,_,m,hm,k',hy⟩ := ((high.conditions p).mp ((tail.conditions p).mp hp).1).2 x y edge
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
  exact ⟨hm,hy⟩

include hw high tail kb outside in
theorem tail_dense (ob : M.IsOrdinal β) (wk : M.mem ω κ) :
    (∀ n, M.mem n ω → ∀ p, M.mem p B →
      ∃ q, M.mem q B ∧ Entry_d M q p S ∧ ∃ y, M.mem y κ ∧ Cell κ n y q) ∧
    (∀ y, M.mem y κ → ∀ p, M.mem p B →
      ∃ q, M.mem q B ∧ Entry_d M q p S ∧ ∃ n, M.mem n ω ∧ Cell κ n y q) := by
  constructor
  · intro n hn p hp
    by_cases h : ∃ y, Cell κ n y p
    · obtain ⟨y,hit⟩ := h
      exact ⟨p,hp,(tail.poset C).refl _ hp,y,(cell_bound C high tail hp hit).2,hit⟩
    obtain ⟨q,hq,qp,hit⟩ := fill_slot C hw high tail kb outside hp hn wk (ob.transitive κ kb _ wk) h
    exact ⟨q,hq,qp,ω,wk,hit⟩
  · intro y hy p hp
    obtain ⟨n,hn,free⟩ := fresh_slot C hw κ ((high.conditions p).mp ((tail.conditions p).mp hp).1).1
    obtain ⟨q,hq,qp,hit⟩ := fill_slot C hw high tail kb outside hp hn hy (ob.transitive κ kb _ hy) free
    exact ⟨q,hq,qp,n,hn,hit⟩

omit C in
theorem cell_image {N : Structure.{u}} (ZM : M.Models ZF) (ZN : N.Models ZF) (i : FullMap M N)
    {p n y : M.Domain} (h : Cell κ n y p) : Cell (i.map κ) (i.map n) (i.map y) (i.map p) := by
  obtain ⟨x,k,xy⟩ := h
  exact ⟨i.map x,image_kpair_l i.map i.full k,
    (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1 _ _ _).mp xy⟩

omit C in
theorem cell_pull {N : Structure.{u}} (ZM : M.Models ZF) (ZN : N.Models ZF) (i : FullMap M N)
    {p n y : M.Domain} (h : Cell (i.map κ) (i.map n) (i.map y) (i.map p)) : Cell κ n y p := by
  obtain ⟨x,k,xy⟩ := h
  obtain ⟨t,kt⟩ := (kp_pair_l (ZF.modelsKP ZM)).total κ n
  obtain rfl := kpair_unique_l N ZN.1 k (image_kpair_l i.map i.full kt)
  exact ⟨t,kt,(image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1 _ _ _).mpr xy⟩

end UltimateL.Sealing.Levy
