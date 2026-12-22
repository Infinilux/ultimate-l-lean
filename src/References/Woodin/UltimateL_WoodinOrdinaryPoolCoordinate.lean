import UltimateL_SharedCuts
import UltimateL_WoodinSmallTail
import UltimateL_WoodinDerivedHCUnion
import UltimateL_WoodinStationaryPool

/-! # Collapsing the actual ground pool at one bounded coordinate

The last row of the literal ordinary collapse is dense-equivalent to finite
sequences; pull the *given* generic backwards, and transfer its surjection
back to the given extension. This is not just an existence assertion for an
unrelated collapse generic. The checked pool is the ground pool of measures;
it need not be the set of all measures as recomputed after forcing. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem countable_dense {P R Q U F X w} (O : Cond_order_d M P R P)
    (L : Cond_order_d M Q U Q) (d : Dmap_d P R P Q U Q F)
    (before : ∀ {G : M.Domain → Prop} (g : Generic_d M P R P G)
      (i : FullMap M (extension_l M Z P R P G)), (∀ a, Gval_d M P R P G a (i.map a)) →
      (extension_l M Z P R P G).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g)))
        (i.map X) (i.map w))
    {H : M.Domain → Prop} (h : Generic_d M Q U Q H) (e : FullMap M (extension_l M Z Q U Q H))
    (eg : ∀ a, Gval_d M Q U Q H a (e.map a)) :
    (extension_l M Z Q U Q H).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l L Z h)))
      (e.map X) (e.map w) := by
  obtain ⟨p,hp⟩ := h.inhabited
  have r := d.regular_l L
  have g := reg_generic_l O L Z r h (r.dense_hit_l Z L h hp (fun q hq => d.dense q hq.1 hq.2.1))
  obtain ⟨i,ig⟩ := check_map Z O g
  obtain ⟨f,over⟩ := iso_to_full (d.ground_l Z O L h)
  have commute a : f.map (i.map a) = e.map a := ((over a _).mp (ig a)).unique_l L Z h (eg a)
  obtain ⟨k,hk⟩ := before g i ig
  have W := preserves_zf_l L Z h
  have mapped := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    f.map f.inj f.full hk
  exact ⟨f.map k,by simpa only [kp_pair_l,commute] using mapped⟩

/-- The check of any nonempty ordinal κ is countable on the *actual*
κ-row at height κ+1; no regularity or cardinal assumption on κ. -/
theorem ordinary_last_coordinate_countable {w κ β K P U : M.Domain}
    (high : Levy Z w β K P U) (hw : M.IsOmega w) (ob : M.IsOrdinal β)
    (succ : M.SuccessorOf β κ) (inh : ∃ t, M.mem t κ)
    {G : M.Domain → Prop} (g : Generic_d M P U P G) (e : FullMap M (extension_l M Z P U P G))
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    (extension_l M Z P U P G).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z high) Z g)))
      (e.map κ) (e.map w) := by
  obtain ⟨K₀,P₀,U₀,low⟩ := levy_exists Z w κ
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists C K₀ P
  obtain ⟨A,T,space,seq,ord⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨F,tag,_⟩ := ordinary_last_row_dense C low high tail hw ob succ inh space ord
  have ok := ob.mem succ.predecessor_mem
  have incl := ob.transitive.memberSubset succ.predecessor_mem
  obtain ⟨J,V,F₁,prod,O₁,join,_,_⟩ := ordinary_tail_factor C low high tail ok incl hw
  obtain ⟨J₀,V₀,small,O₀⟩ := product_order_l Z (Levy.poset Z low) seq
  obtain ⟨F₂,right⟩ := product_map_right C (Levy.poset Z low) small prod tag
  refine countable_dense C O₁ (Levy.poset Z high) join ?_ g e eg
  intro H h i ig
  refine countable_dense C O₀ O₁ right ?_ h i ig
  intro H' h' j jg
  obtain ⟨b,hb,top⟩ := Levy.top Z hw low
  obtain ⟨r,fn,onto⟩ := small.right_surjection_l Z (Levy.poset Z low) seq O₀ hb top
    (fseq_psurj_l Z hw space ord inh) h' j.map jg
  have W := preserves_zf_l O₀ Z h'
  have num := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W) hw
  obtain ⟨k,hk,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W
    (kp_pair_l (ZF.modelsKP W)) (num.isOrdinal (ZF.modelsKP W)) fn onto
  exact ⟨k,hk⟩

include C in
private theorem join_below {α β δ : M.Domain} (od : M.IsOrdinal δ) (ad : M.mem α δ) (bd : M.mem β δ) :
    ∃ θ, M.mem θ δ ∧ M.MemberSubset α θ ∧ M.MemberSubset β θ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem ad) (od.mem bd) with rfl | ab | ba
  · exact ⟨α,ad,(fun _ h => h),(fun _ h => h)⟩
  · exact ⟨β,bd,(od.mem bd).transitive.memberSubset ab,(fun _ h => h)⟩
  · exact ⟨α,ad,(fun _ h => h),(od.mem ad).transitive.memberSubset ba⟩

/-- Every ground Vδ member has a single proper stage witness. The
stage can be taken after a prescribed bound, with no external WF. -/
theorem bounded_countable_ground_rank {w δ K P U V X η : M.Domain}
    (high : Levy Z w δ K P U) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ V) (xV : M.mem X V) (ηδ : M.mem η δ)
    {G : M.Domain → Prop} (g : Generic_d M P U P G) (e : FullMap M (extension_l M Z P U P G))
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e, M.mem η s.α ∧
      s.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map X) (s.j.map w) := by
  let od := reg.isCardinal.1
  obtain ⟨μ,md,f,inj⟩ := ZFC.inaccessible_member_small_l C hw wd reg sl rank xV
  obtain ⟨ν,nd,mn,en⟩ := join_below C od md ηδ
  obtain ⟨κ,kd,nk,wk⟩ := join_below C od nd wd
  obtain ⟨γ,og,succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (od.mem kd)
  obtain ⟨ξ,xd,kx⟩ := reg.isLimitOrdinal.2.2 κ kd
  have bx : M.MemberSubset γ ξ := by
    intro x h
    rcases (succ x).mp h with h | eq
    · exact (od.mem xd).transitive κ kx x h
    · exact (Z.1.eq_of_same_members x κ eq).symm ▸ kx
  have gd : M.mem γ δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) og (od.mem xd) with eq | lt | gt
    · exact eq.symm ▸ xd
    · exact od.transitive ξ xd γ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ (bx ξ gt)).elim
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨s,eq⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) high g eg hw od gd
  have sg : M.SuccessorOf s.α κ := eq.symm ▸ succ
  have cnt := ordinary_last_coordinate_countable C s.low hw (eq.symm ▸ og) sg ⟨z,wk z zw⟩ s.gen s.j s.ground
  let W := ZFC.models_zf_l s.zfc
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨k,inj'⟩ := ZF.exists_inclusionInjection Z I (fun y hy => nk y (mn y hy))
  obtain ⟨k',inj''⟩ := ZF.exists_compositionInjection Z I inj inj'
  have size := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) s.j.map s.j.inj s.j.full inj''
  obtain ⟨d,small⟩ := cnt
  refine ⟨s,?_,ZF.exists_compositionInjection W J size small⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem ηδ) (od.mem kd) with h | lt | gt
  · exact h.symm ▸ sg.predecessor_mem
  · exact ((od.mem s.lt).transitive κ sg.predecessor_mem η lt)
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (nk κ (en κ gt))).elim

/-- For any fixed tree coding columns, choose the critical point once, before
all smaller target heights, and count its old complete-measure pool at
one literal bounded stage of the prescribed generic. This does not produce
the scale tree or its absolute complement. -/
theorem steel_reflecting_pool_bounded {w δ K P U Q T η : M.Domain}
    (high : Levy Z w δ K P U) (hw : M.IsOmega w) (wd : Woodin_d I δ) (ηδ : M.mem η δ)
    {G : M.Domain → Prop} (g : Generic_d M P U P G) (e : FullMap M (extension_l M Z P U P G))
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    ∃ V A κ pool, V_d I δ V ∧ M.mem η κ ∧ M.mem κ δ ∧ Wd_strong_d I w δ V A κ ∧
      (∀ p s a, KPair_d M p s a → M.mem p V → (M.mem p A ↔ ColumnNode (M:=M) w δ Q T p)) ∧
      CompletePool (M:=M) w κ pool ∧ ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e,
        M.mem κ s.α ∧ ∀ t : OrdinaryHCStage (w:=w) (δ:=δ) C e, M.MemberSubset s.α t.α →
        t.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map pool) (t.j.map w) := by
  obtain ⟨v,V,ov,vδ,reg,sl,rank,wood⟩ := wd
  obtain rfl := ov.eq_l Z.1 hw
  obtain ⟨A,κ,on,lo,strong,codes⟩ := tree_reflecting_above Z ov rank reg.isLimitOrdinal ηδ wood Q T
  obtain ⟨pool,good⟩ := complete_pool_exists Z ov κ
  have small := complete_pool_rank Z ov vδ reg.isLimitOrdinal rank lo good
  obtain ⟨s,ks,f,hf⟩ := bounded_countable_ground_rank C high ov vδ reg sl rank small lo g e eg
  refine ⟨V,A,κ,pool,rank,on,lo,strong,codes,good,s,ks,?_⟩
  intro t st
  obtain ⟨i,chk,_⟩ := s.bridge t (preserves_zf_l (Levy.poset Z high) Z g) reg.isCardinal.1 st ov
  let W := ZFC.models_zf_l t.zfc
  have mapped := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    i.map i.inj i.full hf
  exact ⟨i.map f,by simpa only [kp_pair_l,chk] using mapped⟩

#print axioms steel_reflecting_pool_bounded
#print axioms ordinary_last_coordinate_countable
#print axioms bounded_countable_ground_rank
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
