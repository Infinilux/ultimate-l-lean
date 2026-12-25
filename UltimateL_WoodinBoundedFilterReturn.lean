import UltimateL_WoodinBoundedRealReturn
import UltimateL_WoodinOrdinaryPoolCoordinate
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-!
# The actual bounded generic returns; no enumeration in N is assumed

At a later proper cut κ+1 the ordinal κ is countable. Code the bounded
generic as a subset of κ via a *ground* injection. The ordinal subset,
not the enumeration, returns by a single real and the commutative ground
diagram. Decode along the original ground injection inside N.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u v z

private theorem hc_subset {L : Structure.{u}} (Z : L.Models ZF) {w κ H : L.Domain}
    (hw : L.IsOmega w) (ok : L.IsOrdinal κ)
    (cnt : L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) κ w)
    (sub : L.MemberSubset H κ) : Kh_counted_d w H := by
  obtainₛ T,ins := ⟪κ ∪ {H}⟫
  obtain ⟨h,fn,inj⟩ := ZF.countable_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw cnt ins
  refine ⟨T,h,?_,(ins H).mpr (.inr rfl),fn0_of_function_l (ZF.modelsKP Z) fn,
    fun a _ b _ y _ => inj a b y⟩
  intro a ha b hb
  rcases (ins a).mp ha with h | rfl
  · exact (ins b).mpr (.inl (ok.transitive a h b hb))
  · exact (ins b).mpr (.inl (sub b hb))

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi g eg in
/-- The injection is in the ground and the countability is in a proper
bounded extension. No regularity or strong limit at δ is needed. -/
theorem filter_coding_stage (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (s : Stage) :
    ∃ (κ d : M.Domain) (t : Stage), M.MemberSubset s.α κ ∧ M.SuccessorOf t.α κ ∧
      M.IsSetInjectionFromTo I d s.P₀ κ ∧ M.MemberSubset s.P₀ t.P₀ ∧
      t.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)))
        (t.j.map κ) (t.j.map w) := by
  have od := card.1.1
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card.1,ZF.exists_inclusionInjection Z I (od.transitive.memberSubset card.2)⟩
  obtain ⟨ν,nd,inf,sm,_⟩ := ZF.common_cardinal_l I Z od card.2 s.lt card.2
  -- κ can be an arbitrary ordinal above both the size bound ν and
  -- the required cut. In particular δ need not be a limit cardinal.
  obtain ⟨κ,kd,ak,nk⟩ : ∃ κ, M.mem κ δ ∧ M.MemberSubset s.α κ ∧ M.MemberSubset ν κ := by
    rcases od.compare_eq_l Z.1 s.lt nd with eq | lt | gt
    · exact ⟨ν,nd,fun _ h => eq ▸ h,fun _ h => h⟩
    · exact ⟨ν,nd,(od.mem nd).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨s.α,s.lt,fun _ h => h,(od.mem s.lt).transitive.memberSubset gt⟩
  obtain ⟨β,ob,step⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (od.mem kd)
  obtain ⟨η,ed,ke⟩ := lim.2.2 κ kd
  have be : M.MemberSubset β η := by
    intro x xb
    rcases (step x).mp xb with xk | eq
    · exact (od.mem ed).transitive κ ke x xk
    · exact (Z.1.eq_of_same_members x κ eq).symm ▸ ke
  have bd := KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) ob (od.mem ed) be od.transitive ed
  obtain ⟨t,ht⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg hw od bd
  have last : M.SuccessorOf t.α κ := ht.symm ▸ step
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨f,fi⟩ := inf.2
  obtain ⟨r,rn,_⟩ := fi.1.2.2 z zw
  have cnt := ordinary_last_coordinate_countable C t.low hw (od.mem t.lt) last
    ⟨r,nk r rn⟩ t.gen t.j t.ground
  have at₀ : M.MemberSubset s.α t.α := fun x h => (last x).mpr (.inl (ak x h))
  obtain ⟨_,emb,edge⟩ := initial_embedding C s.low t.low (od.mem s.lt) at₀ hw
  have sub p (hp : M.mem p s.P₀) := (emb.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  have ks := ZF.infinite_product_l I Z hw inf sm inf.2 s.low.positions
  obtain ⟨X,cart⟩ := ZF.exists_cartesianProduct Z I s.K₀ s.α
  have xs := ZF.infinite_product_l I Z hw inf ks sm cart
  have size : M.CardinalLessOrEqual I s.P₀ ν := by
    apply Prep.finite_subsets_card_le_l I Z hw inf xs
    intro p hp
    have funp := ((s.low.conditions p).mp hp).1
    refine ⟨?_,funp.2⟩
    intro z hz
    obtain ⟨x,y,xy⟩ := funp.1.1.1 z hz
    have hxy := funp.1.2 x y ⟨z,xy,hz⟩
    exact (cart z).mpr ⟨x,hxy.1,y,hxy.2,xy⟩
  obtain ⟨r₀,rr⟩ := size
  obtain ⟨t₀,tt⟩ := ZF.exists_inclusionInjection Z I nk
  obtain ⟨d,dd⟩ := ZF.exists_compositionInjection Z I rr tt
  exact ⟨κ,d,t,ak,last,dd,sub,cnt⟩


variable {N : Structure.{v}} {V : Structure.{z}}
    (ZN : N.Models ZF) (ZV : V.Models ZF)
    (k : FullMap M N) (i : FullMap E V) (j : FullMap N V)
    (square : ∀ x, i.map (e.map x) = j.map (k.map x))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w))
    (reach : ∀ x, StandardRStar Z w δ P U G x → V.mem (i.map x) (j.map R))
include hi g eg ZV square real dc reach

/-- No actual generic, collapse enumeration or arbitrary subset of the
ground poset is assumed to belong to the original real model. -/
theorem bounded_filter_return (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (s : Stage) :
    ∃ D, N.MemberSubset D (k.map s.P₀) ∧
      ∀ p, N.mem (k.map p) D ↔ M.mem p s.P₀ ∧ G p := by
  obtain ⟨κ,d,t,_,last,inj,sub,cnt⟩ := filter_coding_stage C hi g eg hw card s
  let W := ZFC.models_zf_l t.zfc
  have wk := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
  have oκ := (card.1.1.mem t.lt).mem last.predecessor_mem
  have ot := image_ordinal_l t.j.map t.j.inj t.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) oκ
  obtain ⟨L,lg,_⟩ := t.gen.value_set_l Z (Levy.poset Z t.low) t.j.map t.ground
  let b := t.j.map κ
  let c := t.j.map d
  obtainₛ B,read := ⟪ξ ∈ b | ∃ p ∈ L, entry_sat_l(p,ξ,c)⟫
  have small := hc_subset W wk ot cnt (H:=B) (fun ξ h => ((read ξ).mp h).1)
  have et := image_entry_iff_l t.j.map t.j.inj t.j.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have mark (p ξ : M.Domain) (px : Entry_d M p ξ d) :
      t.model.mem (t.j.map ξ) B ↔ G p := by
    constructor
    · intro h
      obtain ⟨_,q,qL,qx⟩ := (read _).mp h
      obtain ⟨r,gr,rfl⟩ := (lg q).mp qL
      have eq := inj.2 r p ξ ((et r ξ d).mpr qx) px
      exact eq ▸ gr.2
    · intro gp
      exact (read _).mpr ⟨t.j.mem.mpr (inj.1.output_mem_of_pairMember px),t.j.map p,
        (lg _).mpr ⟨p,⟨sub p (inj.1.input_mem_of_pairMember px),gp⟩,rfl⟩,(et p ξ d).mp px⟩
  obtain ⟨f,g₀,idx⟩ := kc_index_exists_l Z hw
  have idxT := idx.image_l Z W t.j.map t.j.inj t.j.full hw
  have idxN := idx.image_l Z ZN k.map k.inj k.full hw
  let u := t.i.composed i
  have comm (x : M.Domain) : u.map (t.j.map x) = j.map (k.map x) :=
    (congrArg i.map (t.square x)).trans (square x)
  have all r (fr : Fn0_d (t.j.map w) (t.j.map w) r) :
      ∃ y, N.mem y R ∧ j.map y = u.map r :=
    (j.full R _).mp (reach _ (standard_of_stage C hi g eg hw card.1.1 t fr))
  obtain ⟨B',_,eq⟩ := bounded_hc_return W ZN ZV u j wk real dc idxT idxN
    (comm w) (comm f) (comm g₀) all small
  have back (ξ : M.Domain) : N.mem (k.map ξ) B' ↔ t.model.mem (t.j.map ξ) B := by
    rw [← j.mem,eq,← comm,u.mem]
  let X := k.map s.P₀
  let D := k.map d
  obtainₛ H,filter := ⟪p ∈ X | ∃ ξ ∈ B', entry_sat_l(p,ξ,D)⟫
  have en := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨H,fun p hp => ((filter p).mp hp).1,fun p => ?_⟩
  constructor
  · intro h
    obtain ⟨hp,y,hy,py⟩ := (filter _).mp h
    have pm := k.mem.mp hp
    obtain ⟨ξ,_,px⟩ := inj.1.2.2 p pm
    have fn := image_injection_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
      k.map k.inj k.full inj
    have ey := fn.1.1.2 _ _ _ py ((en p ξ d).mp px)
    exact ⟨pm,(mark p ξ px).mp ((back ξ).mp (ey ▸ hy))⟩
  · rintro ⟨hp,gp⟩
    obtain ⟨ξ,_,px⟩ := inj.1.2.2 p hp
    exact (filter _).mpr ⟨k.mem.mpr hp,k.map ξ,(back ξ).mpr ((mark p ξ px).mpr gp),
      (en p ξ d).mp px⟩

#print axioms filter_coding_stage
#print axioms bounded_filter_return
end UltimateL.Intro.WeakCollapse.ProductLevy
