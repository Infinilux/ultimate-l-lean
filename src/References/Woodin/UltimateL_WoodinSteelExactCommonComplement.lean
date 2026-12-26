import UltimateL_WoodinSteelFullHeightWindow
import UltimateL_WoodinSteelCommonProbeRejection

/-! Exact local Steel 3.5 complement for the full moved tree i(T*).
The positive window uses the same real/tree as the small-forcing rank
on the negative side; no positive or negative equality is assumed. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} (CM : M.Models ZFC) (CN : N.Models ZFC) (b : FullMap M N)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {B R : M.Domain} (O : Cond_order_d M B R B)
variable {g : N.Domain → Prop} (gen : Generic_d N (b.map B) (b.map R) (b.map B) g)
local_alias "E" => extension_l N W (b.map B) (b.map R) (b.map B) g

theorem steel_common_probe_exact_labels
    (k : FullMap N E) (gk : ∀ a, Gval_d N (b.map B) (b.map R) (b.map B) g a (k.map a))
    {w P Q T A κ θ U C J Λ μ β zero : M.Domain} {X V F i : N.Domain}
    (carrier : ∀ y, N.mem y X ↔ ∃ a, b.map a = y)
    (closed : SubsetCover b μ) (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ) (inh : ∃ x, M.mem x P)
    (pool : Rq_complete_pool_d w P κ U) (old : Rq_pool_quotients_d Z w P θ U C J)
    (pair : M.IsCartesianProduct I Q w P) (words : Fseq_space_d I w Q A) (tree : Tree_d A T)
    (card : M.IsCardinal I θ) (wκ : M.mem w κ) (μκ : M.mem μ κ) (κθ : M.mem κ θ)
    (small : M.CardinalLessOrEqual I B μ) (βθ : M.mem β θ) (ordinarySize : M.CardinalLessOrEqual I A β)
    (zΛ : M.mem zero Λ) (range : ∀ u a, Rq_label_bound_d J u a → M.mem a Λ)
    (win : PositiveWindow (M:=N) (b.map w) (b.map P) (b.map Q) (b.map T)
      (b.map P) (b.map Q) (b.map T) V F i)
    (sub : N.MemberSubset V (b.map U)) :
    let ZE := preserves_zf_l (image_cond_order_l (ZF.modelsKP Z) W.1 b.map b.inj b.full O) W gen
    let K := kp_pair_l (ZF.modelsKP ZE)
    let c := b.composed k
    ∀ L idx, Fseq_space_d K (c.map w) (k.map V) L → E.IsSetInjectionFromTo K idx L (c.map w) →
      ∀ x, Fn0_d (c.map w) (c.map w) x →
        (¬ Tp_projection_d K (c.map w) (c.map w) (c.map Q) (c.map A) (c.map T) x ↔
         ∃ f, Fn0_d (c.map w) (c.map Λ) f ∧ Rq_checks_d (c.map w) (c.map P) (c.map Q) (c.map T)
           (k.map V) idx (c.map θ) (c.map J) (c.map w) x f) := by
  intro ZE K c L idx ws ix x fx
  have O' := image_cond_order_l (ZF.modelsKP Z) W.1 b.map b.inj b.full O
  let CE := preserves_zfc_l O' CN gen
  have below := (image_subset_iff_l k.map k.inj k.full).mpr sub
  refine ⟨steel_common_probe_all_rejections CM W b O gen k gk carrier closed hw inf inh pool old pair words tree
    card wκ μκ κθ small βθ ordinarySize zΛ range _ L idx below ws ix x fx,?_⟩
  rintro ⟨ℓ,fl,checks⟩ pos
  have ω := image_omega_kp_l c.map c.inj c.full Z (ZF.modelsKP ZE) hw
  have qr := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) c.map c.inj c.full pair
  have wf := image_fseq_l Z ZE c.map c.inj c.full hw ω words
  obtain ⟨f,br⟩ := steel_projection_gives_through ZE ω qr wf fx pos
  exact steel_positive_window_disjoint Z CN b CE k hw inh old win sub ws ix.1 br fl checks

variable {N₀ : Structure.{z}} (W₀ : N₀.Models ZF) (d : FullMap N N₀)
local_alias "K₀" => kp_pair_l (ZF.modelsKP W₀)

/-- The complement's single actual tree is chosen in the numbering
stage before the further probe or the real. The map out of that stage
must agree on the original ground with the common generic lift; the
native size and subset-cover assumptions are explicit. -/
theorem steel_common_probe_exact_tree
    {w P Q T A κ θ U C J Λ μ β zero : M.Domain} {X V F i : N.Domain} {L idx Y D : N₀.Domain}
    (carrier : ∀ y, N.mem y X ↔ ∃ a, b.map a = y)
    (closed : SubsetCover b μ) (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ) (inh : ∃ x, M.mem x P)
    (pool : Rq_complete_pool_d w P κ U) (old : Rq_pool_quotients_d Z w P θ U C J)
    (pair : M.IsCartesianProduct I Q w P) (words : Fseq_space_d I w Q A) (tree : Tree_d A T)
    (card : M.IsCardinal I θ) (wκ : M.mem w κ) (μκ : M.mem μ κ) (κθ : M.mem κ θ)
    (βθ : M.mem β θ) (ordinarySize : M.CardinalLessOrEqual I A β)
    (zΛ : M.mem zero Λ) (range : ∀ u a, Rq_label_bound_d J u a → M.mem a Λ)
    (win : PositiveWindow (M:=N) (b.map w) (b.map P) (b.map Q) (b.map T)
      (b.map P) (b.map Q) (b.map T) V F i)
    (sub : N.MemberSubset V (b.map U))
    (ws : Fseq_space_d K₀ (d.map (b.map w)) (d.map V) L)
    (ix : N₀.IsSetInjectionFromTo K₀ idx L (d.map (b.map w)))
    (prod : N₀.IsCartesianProduct K₀ Y (d.map (b.map w)) (d.map (b.map Λ))) (wsY : Fseq_space_d K₀ (d.map (b.map w)) Y D) :
    ∃ S, Tree_d D S ∧
    ∀ {B R : M.Domain} (O : Cond_order_d M B R B) {g : N.Domain → Prop}
        (gen : Generic_d N (b.map B) (b.map R) (b.map B) g)
        (k : FullMap N (extension_l N W (b.map B) (b.map R) (b.map B) g))
        (a : FullMap N₀ (extension_l N W (b.map B) (b.map R) (b.map B) g)),
      (∀ y, k.map y = a.map (d.map y)) →
      (∀ y, Gval_d N (b.map B) (b.map R) (b.map B) g y (k.map y)) →
      M.CardinalLessOrEqual I B μ →
      let ZE := preserves_zf_l (image_cond_order_l (ZF.modelsKP Z) W.1 b.map b.inj b.full O) W gen
      let K := kp_pair_l (ZF.modelsKP ZE)
      let c := b.composed k
      ∀ x, Fn0_d (c.map w) (c.map w) x →
        (Tp_projection_d K (c.map w) (c.map w) (a.map Y) (a.map D) (a.map S) x ↔
         ¬ Tp_projection_d K (c.map w) (c.map w) (c.map Q) (c.map A) (c.map T) x) := by
  let c₀ := b.composed d
  obtain ⟨S,treeS,read⟩ := steel_mixed_tree_after_full_copy Z W₀ c₀ (Q:=Q) (T:=T) (idx:=idx)
    hw inh old ((image_subset_iff_l d.map d.inj d.full).mpr sub) prod wsY
  refine ⟨S,treeS,?_⟩
  intro B R O g gen k a comm gk small ZE K c x fx
  have ω₀ := image_omega_kp_l c₀.map c₀.inj c₀.full Z (ZF.modelsKP W₀) hw
  have ω := image_omega_kp_l a.map a.inj a.full W₀ (ZF.modelsKP ZE) ω₀
  have wf := image_fseq_l W₀ ZE a.map a.inj a.full ω₀ ω ws
  have ixa := image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) a.map a.inj a.full ix
  have wF : Fseq_space_d K (c.map w) (k.map V) (a.map L) := by simpa only [c,FullMap.composed,comm] using! wf
  have iF : (extension_l N W (b.map B) (b.map R) (b.map B) g).IsSetInjectionFromTo K (a.map idx) (a.map L) (c.map w) :=
    by simpa only [c,FullMap.composed,comm] using! ixa
  have ct := steel_common_probe_exact_labels CM CN b O gen k gk carrier closed hw inf inh pool old pair words tree
    card wκ μκ κθ small βθ ordinarySize zΛ range win sub (a.map L) (a.map idx) wF iF x fx
  have fx' : Fn0_d (a.map (c₀.map w)) (a.map (c₀.map w)) x := by simpa only [c,c₀,FullMap.composed,comm] using! fx
  have eq := read ZE a x fx'
  simpa only [c,c₀,FullMap.composed,comm] using! eq.trans (by simpa only [c,c₀,FullMap.composed,comm] using! ct.symm)

#print axioms steel_common_probe_exact_tree
#print axioms steel_common_probe_exact_labels
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
