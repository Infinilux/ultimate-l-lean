import UltimateL_WoodinSteelOuterSubpoolRead
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement

/-! The coverage half of Steel 3.5 with the enumeration in the outer
universe. Only the real, not the pool, index, or assignment, is
required to be captured in the small native generic extension. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC) {B R : M.Domain} {G : M.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R B G

theorem steel_captured_rejection_outer_labels (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (e : FullMap M E) (values : ∀ x, Gval_d M B R B G x (e.map x))
    {w P Q T A κ θ U C J Λ μ β z : M.Domain}
    (hw : M.IsOmega w) (inh : ∃ x, M.mem x P)
    (pool : Rq_complete_pool_d w P κ U) (old : Rq_pool_quotients_d Z w P θ U C J)
    (pair : M.IsCartesianProduct I Q w P) (words : Fseq_space_d I w Q A) (tree : Tree_d A T)
    (card : M.IsCardinal I θ) (wκ : M.mem w κ) (μκ : M.mem μ κ) (κθ : M.mem κ θ)
    (small : M.CardinalLessOrEqual I B μ) (βθ : M.mem β θ) (ordinarySize : M.CardinalLessOrEqual I A β)
    (zΛ : M.mem z Λ) (range : ∀ U a, Rq_label_bound_d J U a → M.mem a Λ)
    {D : Structure.{v}} (W : D.Models ZF) (b : FullMap E D) {V L idx : D.Domain}
    (sub : D.MemberSubset V (b.map (e.map U)))
    (ws : Fseq_space_d (kp_pair_l (ZF.modelsKP W)) (b.map (e.map w)) V L)
    (ix : D.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP W)) idx L (b.map (e.map w)))
    (x : E.Domain) (fx : Fn0_d (e.map w) (e.map w) x)
    (no : ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (b.map (e.map w)) (b.map (e.map w)) (b.map (e.map Q))
      (b.map (e.map A)) (b.map (e.map T)) (b.map x)) :
    ∃ f, Fn0_d (b.map (e.map w)) (b.map (e.map Λ)) f ∧
      Rq_checks_d (b.map (e.map w)) (b.map (e.map P)) (b.map (e.map Q)) (b.map (e.map T)) V idx
        (b.map (e.map θ)) (b.map (e.map J)) (b.map (e.map w)) (b.map x) f := by
  let ZN := preserves_zf_l O Z gen
  let CN := preserves_zfc_l O CM gen
  let k := ZF.modelsKP ZN
  let K := kp_pair_l k
  have wn := image_omega_kp_l e.map e.inj e.full Z k hw
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨j,ck,_,_⟩ := check_map_l O Z gen hp
  have ec (a t) (ct : Check_d M p a t) : Qval_d M B R B G t (e.map a) :=
    ((gval_check_map_l O Z gen hp j ck a (e.map a)).mp (values a)) ▸ ck a t ct
  obtain ⟨i,ii⟩ := small
  have card' := small_cardinal_l O CM gen hw (card.1.transitive κ κθ w wκ)
    (card.1.transitive κ κθ μ μκ) ⟨i,ii⟩ hp e.map e.inj e.full ec card
  obtain ⟨C',F,U',π,lift,bij,edges,_⟩ := rq_force_pool_l CM O gen hp e.inj e.full ec hw μκ ii pool old
  obtain ⟨_,_,new,aligned⟩ := rq_reindex_charts_l Z ZN e.map e.inj e.full CN hw wn old lift bij edges
  obtain ⟨_,si⟩ := ordinarySize
  have si' := image_injection_l (hEN:=ZN.1) (hPN:=KP.exists_pair k) e.map e.inj e.full si
  have size : ¬ E.CardinalLessOrEqual K (e.map θ) (e.map A) := fun ⟨_,bad⟩ =>
    ZF.cardinal_not_le_member_l K ZN card' (e.mem.mpr βθ) (ZF.exists_compositionInjection ZN K bad si')
  have pair' := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair k) e.map e.inj e.full pair
  have nativeNo p := no (Tp_projection_d.image_l ZN W b.map b.inj b.full pair' p)
  obtain ⟨D₀,H,dom,labels⟩ := steel_rejected_raw_catalog Z ZN e CN hw inh old new aligned pair'
    (image_fseq_l Z ZN e.map e.inj e.full hw wn words) (image_tree_l e.map e.inj e.full tree) card'.1 size range fx nativeNo
  exact steel_read_outer_subpool Z ZN W e b hw inh old fx dom labels sub ws ix (b.mem.mpr (e.mem.mpr zΛ)) range

#print axioms steel_captured_rejection_outer_labels
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
