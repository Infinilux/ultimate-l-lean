import UltimateL_WoodinGHReadyPairSupport
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate

/-! The original decoder's own (possibly nonstandard) ordinal-pair
certificates have a bounded matrix using their original witnesses. No
KP, Cartesian-product closure or rud closure in the test carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1500000

set_predicate GhNormOrdGrid / ghNormOrdGrid_m (d X R) in M :=
  ⟪Oc_grid_d(d,X) ∧ (∀ t ∈ R, ∃ i ∈ X, ∃ j ∈ X,kpair0_sat_l(t,i,j)) ∧
    ∀ i ∈ X, ∀ j ∈ X,rd_entry0_sat_l(i,j,R) ↔ Oc_less_d(d,i,j)⟫
theorem gh_norm_ord_grid_delta {n} (d X R : Term n) : (ghNormOrdGrid_m d X R).IsDelta0 :=
  .conj (oc_grid_delta_l ..) <| .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) <|
  .forallMem _ <| .forallMem _ <| .iff (rd_entry0_delta_l ..) (oc_less_delta_l ..)

theorem gh_norm_ord_grid_iff {d X R : M.Domain} :
    GhNormOrdGrid (M:=M) d X R ↔ M.IsCanonicalOrdinalPairOrder J R X d := by
  constructor
  · rintro ⟨base,edges,order⟩
    have on {i j : M.Domain} (ij : Rd_entry_d i j R) : M.mem i X ∧ M.mem j X := by
      obtain ⟨p,ip,pr⟩ := ij
      obtain ⟨i',ix,j',jx,p'⟩ := edges p pr
      obtain ⟨ei,ej⟩ := kpair_injective_l M p' ip
      exact ⟨ei ▸ ix,ej ▸ jx⟩
    refine ⟨(oc_grid_read_l Z.1 (KP.exists_pair K)).mp base,
      ⟨fun p pr=>by obtain ⟨i,_,j,_,hp⟩ := edges p pr;exact ⟨i,j,hp⟩,fun _ _ h=>on h⟩,?_⟩
    intro i j
    refine ⟨fun h => ?_,fun ⟨ix,jx,h⟩=>(order i ix j jx).mpr ((oc_less_read_l Z.1 (KP.exists_pair K) base ix jx).mpr h)⟩
    obtain ⟨ix,jx⟩ := on h
    exact ⟨ix,jx,(oc_less_read_l Z.1 (KP.exists_pair K) base ix jx).mp ((order i ix j jx).mp h)⟩
  · intro h
    have grid := (oc_grid_read_l Z.1 (KP.exists_pair K)).mpr h.1
    refine ⟨grid,?_,fun i ix j jx=>?_⟩
    · intro p pr
      obtain ⟨i,j,pair⟩ := h.2.1.1 p pr
      obtain ⟨hi,hj⟩ := h.2.1.2 i j ⟨p,pair,pr⟩
      exact ⟨i,hi,j,hj,pair⟩
    · exact (h.2.2 i j).trans ⟨fun h=>(oc_less_read_l Z.1 (KP.exists_pair K) grid ix jx).mpr h.2.2,
        fun h=>⟨ix,jx,(oc_less_read_l Z.1 (KP.exists_pair K) grid ix jx).mp h⟩⟩

set_predicate GhNormPrefix / ghNormPrefix_m (X R p D c F) in M :=
 ⟪Formula.satisfies_subset_iff(D,X) ∧ (∀ y ∈ X,y ∈ D ↔ rd_entry0_sat_l(y,p,R)) ∧
   Fn0_d(D,c,F) ∧ (∀ q ∈ c, ∃ a ∈ D,rd_entry0_sat_l(a,q,F)) ∧
   (∀ a ∈ D,∀ b ∈ X,rd_entry0_sat_l(b,a,R) → b ∈ D) ∧
   ∀ a ∈ D,∀ d ∈ c,rd_entry0_sat_l(a,d,F) →
      (∀ e ∈ d,∃ b ∈ D,rd_entry0_sat_l(b,a,R) ∧ rd_entry0_sat_l(b,e,F)) ∧
      (∀ b ∈ D,∀ e ∈ c, rd_entry0_sat_l(b,a,R) → rd_entry0_sat_l(b,e,F) → e ∈ d)⟫
theorem gh_norm_prefix_delta {n} (X R p D c F : Term n) : (ghNormPrefix_m X R p D c F).IsDelta0 :=
 .conj (.atom ..) <| .conj (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) <|
 .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <|
 .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))) <|
 .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
 .conj (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) <|
 .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (.mem ..)

theorem gh_norm_prefix_iff {X R p D c F : M.Domain} :
    GhNormPrefix (M:=M) X R p D c F ↔ M.IsPredecessorSet J D R X p ∧
       M.IsWellOrderCollapseFunction J F R X D ∧ M.IsRangeOf J c F := by
  constructor
  · rintro ⟨dx,pred,fn,onto,initial,row⟩
    let funs := fn0_function_l K fn
    refine ⟨fun y=>⟨fun h=>⟨dx y h,(pred y (dx y h)).mp h⟩,fun ⟨yx,h⟩=>(pred y yx).mpr h⟩,
      ⟨funs.1,funs.2.1,⟨dx,initial⟩,?_⟩,fun y=>⟨fun yc=>by obtain ⟨a,_,ay⟩ := onto y yc;exact ⟨a,ay⟩,
        fun ⟨_,ay⟩=>(fn.bound_l ay).2⟩⟩
    intro a ad d edge e
    have ao := row a ad d (fn.bound_l edge).2 edge
    exact ⟨ao.1 e,fun ⟨b,bd,ba,be⟩=>ao.2 b bd e (fn.bound_l be).2 ba be⟩
  · rintro ⟨pred,col,ran⟩
    let funs : M.IsSetFunctionFromTo J F D c := ⟨col.1,col.2.1,fun a h=>by
      obtain ⟨d,ad⟩ := (col.2.1 a).mp h
      exact ⟨d,(ran d).mpr ⟨a,ad⟩,ad⟩⟩
    refine ⟨col.2.2.1.1,fun y yx=>(pred y).trans (and_iff_right yx),fn0_of_function_l K funs,
      fun d dc=>by obtain ⟨a,ad⟩ := (ran d).mp dc;exact ⟨a,funs.input_mem_of_pairMember ad,ad⟩,
      col.2.2.1.2,fun a ha d _ edge=>⟨fun e=>(col.2.2.2 a ha d edge e).mp,
      fun b bd e _ ba be=>(col.2.2.2 a ha d edge e).mpr ⟨b,bd,ba,be⟩⟩⟩

set_predicate GhNormPairMatrix / ghNormPairMatrix_m (T a b c) in M using K :=
 ⟪a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ ∃ t ∈ T, ∃ p ∈ T, ∃ X ∈ T, ∃ R ∈ T, ∃ D ∈ T, ∃ F ∈ T,
    kpair0_sat_l(p,a,b) ∧ KP.ord0_sat_l(t) ∧ GhNormOrdGrid(t,X,R) ∧ p ∈ X ∧ GhNormPrefix(X,R,p,D,c,F)⟫

theorem gh_norm_pair_matrix_delta {n} (T a b c : Term n) : (ghNormPairMatrix_m T a b c).IsDelta0 :=
 .conj (.mem ..) <| .conj (.mem ..) <| .conj (.mem ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .conj (KP.ord0_delta_l _) <|
 .conj (gh_norm_ord_grid_delta ..) <| .conj (.mem ..) (gh_norm_prefix_delta ..)

theorem gh_norm_pair_matrix_read {T a b c : M.Domain} :
    GhNormPairMatrix (M:=M) T a b c ↔ GhPairCert J T a b c := by
  constructor
  · rintro ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ord,ordr,px,pre⟩
    obtain ⟨pr,cf,ra⟩ := (gh_norm_prefix_iff Z).mp pre
    exact ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ord,(gh_norm_ord_grid_iff Z).mp ordr,px,pr,cf,ra⟩
  · rintro ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ord,ordr,px,pr,cf,ra⟩
    exact ⟨at',bt,ct,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ord,(gh_norm_ord_grid_iff Z).mpr ordr,px,
      (gh_norm_prefix_iff Z).mpr ⟨pr,cf,ra⟩⟩

#print axioms gh_norm_pair_matrix_read
#print axioms gh_norm_pair_matrix_delta
end UltimateL.Intro.RankMarker
