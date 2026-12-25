import UltimateL_WoodinGHCutPairOrder
import UltimateL_WoodinGHBooleanPacketBound
import UltimateL_WoodinGHBoundedLayerOuter

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {c : M.Domain} (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (ju : Ja_d S β U)

/- The two bounded separations of GHCutPairOrder need only the limit
hypothesis. No regularity or replacement at this cardinal is used. -/
include lim tr ju in
theorem gh_layer_order_mem (tu : M.mem t U) (xu : M.mem X U)
    (order : M.IsCanonicalOrdinalPairOrder J R X t) : M.mem R U := by
  obtain ⟨P,pu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim ju) xu xu
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghCutGridEdge_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_cut_grid_edge_delta .. }
  let ρ : Env M 2 := ⟨fun i => [t,X].get i,fun _ => X⟩
  obtain ⟨H,hu,cut⟩ := plain_jensen_limit_separation Z lim tr ju pu ψ ρ
    (Fin.cases tu (Fin.cases xu (fun i => i.elim0)))
  have eq : H = R := by
    apply Z.1.eq_of_same_members
    intro r
    rw [cut,gh_cut_grid_edge Z order]
    have test : ψ.toUnarySchema.denote ρ r ↔ GhCutGridEdge (M:=M) t X r := by
      simp only [ψ,schema_eval,ghCutGridEdge_sat_l Z.1]
      rfl
    rw [test]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,px,q,qx,pair,_⟩ := h
    exact (prod r).mpr ⟨p,px,q,qx,pair⟩
  exact eq ▸ hu

include lim tr ju in
theorem gh_layer_pred_mem (pu : M.mem p U) (xu : M.mem X U) (ru : M.mem R U)
    (pred : M.IsPredecessorSet J D R X p) : M.mem D U := by
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [p,R].get i,fun _ => R⟩
  obtain ⟨H,hu,cut⟩ := plain_jensen_limit_separation Z lim tr ju xu ψ ρ
    (Fin.cases pu (Fin.cases ru (fun i => i.elim0)))
  have eq : H = D := by
    apply Z.1.eq_of_same_members
    intro q
    rw [cut,pred]
    simp only [ψ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact eq ▸ hu



include Z tr ju in
theorem gh_layer_collapse_mem (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (du : M.mem D U) (ru : M.mem R U) (cb : M.mem c β)
    (wo : M.IsSetCodedWellOrder J R X)
    (collapse : M.IsWellOrderCollapseFunction J F R X D)
    (ran : M.IsRangeOf J c F) : M.mem F U := by
  have fn : M.IsSetFunctionFromTo J F D c := by
    refine ⟨collapse.1,collapse.2.1,?_⟩
    intro x xd
    obtain ⟨i,xi⟩ := (collapse.2.1 x).mp xd
    exact ⟨i,(ran i).mpr ⟨x,xi⟩,xi⟩
  have onto : M.IsSetSurjectiveOnto J F D c := by
    intro i ic
    obtain ⟨x,xi⟩ := (ran i).mp ic
    exact ⟨x,(collapse.2.1 x).mpr ⟨i,xi⟩,xi⟩
  apply gh_layer_table_inside Z tr ju su ready du cb fn onto ru
  intro x y xd yd
  have strict x y i j (xd : M.mem x D) (yd : M.mem y D) (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j F)
      (xy : Rd_entry_d x y R) : M.mem i j :=
    (collapse.2.2.2 y yd j yj i).mpr ⟨x,xd,xy,xi⟩
  constructor
  · intro xy
    obtain ⟨i,ic,xi⟩ := fn.2.2 x xd
    obtain ⟨j,jc,yj⟩ := fn.2.2 y yd
    exact ⟨i,ic,xi,j,jc,yj,strict x y i j xd yd xi yj xy⟩
  · rintro ⟨i,ic,xi,j,jc,yj,ij⟩
    rcases wo.linear.2.2 x (collapse.2.2.1.1 x xd) y (collapse.2.2.1.1 y yd) with eq|xy|yx
    · obtain rfl := Z.1.eq_of_same_members x y eq
      obtain rfl := fn.1.2 x i j xi yj
      exact (KP.mem_irrefl_d K i ij).elim
    · exact xy
    · have ji := strict y x j i yd xd yj xi yx
      exact (KP.mem_irrefl_d K i (((ju.1.mem cb).mem ic).transitive j ji i ij)).elim

include Z tr ju in
set_option maxHeartbeats 1400000 in
/-- Two ordinals below κ have a genuine internal pairing certificate
in any native Ready level above κ. κ need not be regular. -/
theorem gh_layer_pair_inside
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (hw : M.IsOmega w) (card : M.IsCardinal J κ) (wk : M.mem w κ) (kb : M.mem κ β)
    (ak : M.mem a κ) (bk : M.mem b κ) :
    ∃ c, M.mem c κ ∧ GhPairCert J U a b c := by
  have tu := ja_transitive_l S P₀ tr ju.2
  obtain ⟨li,ht⟩ := gh_native_jensen_ready_height Z ju tu su ready
  obtain ⟨c,pair⟩ := oc_pair_exists_l J Z (card.1.mem ak) (card.1.mem bk)
  have inf : M.IsInfiniteCardinal J w κ :=
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive w wk)⟩
  have ck := gh_ordinal_pair_below_infinite_cardinal Z hw inf wk ak bk pair
  obtain ⟨_,p,pab,op⟩ := pair
  have sub := ja_ordinal_subset_l P₀ tr ju.1 ju.2
  have ku := sub κ kb
  obtain ⟨X,xu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z li ju) ku ku
  have px := (prod p).mpr ⟨a,ak,b,bk,pab⟩
  obtain ⟨R,order,wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z J card.1 prod
  obtain ⟨D,F,pred,collapse,ran⟩ := oc_at_value_l J Z card.1 order px op
  have ru := gh_layer_order_mem Z li tr ju ku xu order
  have pu := tu X xu p px
  have du := gh_layer_pred_mem Z li tr ju pu xu ru pred
  have fu := gh_layer_collapse_mem Z tr ju su ready du ru (ju.1.transitive κ kb c ck) wo collapse ran
  exact ⟨c,ck,tu κ ku a ak,tu κ ku b bk,tu κ ku c ck,κ,ku,p,pu,X,xu,R,ru,D,du,F,fu,
    pab,card.1,order,px,pred,collapse,ran⟩

#print axioms gh_layer_order_mem
#print axioms gh_layer_pred_mem
#print axioms gh_layer_collapse_mem
#print axioms gh_layer_pair_inside
end UltimateL.Intro.RankMarker
