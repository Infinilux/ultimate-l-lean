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
variable {w δ A K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi g eg in
/-- The injection is in the ground and the countability is in a proper
bounded extension. No regularity or strong limit at δ is needed. -/
theorem filter_coding_stage (a : Ladder Z w δ A) (s : Stage) :
    ∃ (κ d : M.Domain) (t : Stage), M.mem s.α κ ∧ M.SuccessorOf t.α κ ∧
      M.IsSetInjectionFromTo I d s.P₀ κ ∧ M.MemberSubset s.P₀ t.P₀ ∧
      t.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)))
        (t.j.map κ) (t.j.map w) := by
  obtain ⟨i,κ,ik,ak⟩ := a.cofinal s.α s.lt
  have card := a.card i κ ik
  have inf : M.IsInfiniteCardinal I w κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset card.2)⟩
  have iw := a.seq.input_mem_of_pairMember ik
  obtain ⟨j,succ,jw⟩ := a.omega.1.2 i iw
  obtain ⟨α,cuts⟩ := Ladder.cuts C a
  have step := (Ladder.next C a succ ik (cuts i iw).2 (cuts j jw).2).2
  obtain ⟨t,ht⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg a.omega a.height (cuts j jw).1
  have last : M.SuccessorOf t.α κ := ht.symm ▸ step
  have cnt := ordinary_last_coordinate_countable C t.low a.omega (a.height.mem t.lt) last
    ⟨w,card.2⟩ t.gen t.j t.ground
  have lt := (a.height.mem t.lt).transitive κ last.predecessor_mem s.α ak
  obtain ⟨_,emb,edge⟩ := initial_embedding C s.low t.low (a.height.mem s.lt)
    ((a.height.mem t.lt).transitive.memberSubset lt) a.omega
  have sub p (hp : M.mem p s.P₀) := (emb.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  have sm := ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset ak)
  have ks := ZF.infinite_product_l I Z a.omega inf sm inf.2 s.low.positions
  obtain ⟨X,cart⟩ := ZF.exists_cartesianProduct Z I s.K₀ s.α
  have xs := ZF.infinite_product_l I Z a.omega inf ks sm cart
  have size : M.CardinalLessOrEqual I s.P₀ κ := by
    apply Prep.finite_subsets_card_le_l I Z a.omega inf xs
    intro p hp
    have funp := ((s.low.conditions p).mp hp).1
    refine ⟨?_,funp.2⟩
    intro z hz
    obtain ⟨x,y,xy⟩ := funp.1.1.1 z hz
    have hxy := funp.1.2 x y ⟨z,xy,hz⟩
    exact (cart z).mpr ⟨x,hxy.1,y,hxy.2,xy⟩
  obtain ⟨d,dd⟩ := size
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
theorem bounded_filter_return (a : Ladder Z w δ A) (s : Stage) :
    ∃ D, N.MemberSubset D (k.map s.P₀) ∧
      ∀ p, N.mem (k.map p) D ↔ M.mem p s.P₀ ∧ G p := by
  obtain ⟨κ,d,t,_,last,inj,sub,cnt⟩ := filter_coding_stage C hi g eg a s
  let W := ZFC.models_zf_l t.zfc
  have wk := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) a.omega
  have oκ := (a.height.mem t.lt).mem last.predecessor_mem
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
  obtain ⟨f,g₀,idx⟩ := kc_index_exists_l Z a.omega
  have idxT := idx.image_l Z W t.j.map t.j.inj t.j.full a.omega
  have idxN := idx.image_l Z ZN k.map k.inj k.full a.omega
  let u := t.i.composed i
  have comm (x : M.Domain) : u.map (t.j.map x) = j.map (k.map x) :=
    (congrArg i.map (t.square x)).trans (square x)
  have all r (fr : Fn0_d (t.j.map w) (t.j.map w) r) :
      ∃ y, N.mem y R ∧ j.map y = u.map r :=
    (j.full R _).mp (reach _ (standard_of_stage C hi g eg a.omega a.height t fr))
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
