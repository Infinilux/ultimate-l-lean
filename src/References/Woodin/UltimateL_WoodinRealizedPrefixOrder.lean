import UltimateL_WoodinRealizedProbeBudget
import UltimateL_WoodinSeedPosetAlignment

/-! # The original prefix on the two actual copies of its order

A Lévy relation can contain irrelevant very high objects; an equality
of the copied and elementary images of the entire relation is therefore
not available. On the actual conditions below the critical rank their
edges do agree, even for this unnormalized original order. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T θ V : M.Domain} {j c : M.Domain → N.Domain} {s W π σ : N.Domain}
variable (seed : Seed C CN δ T j s) (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V)
    (rank : V_d I θ T) (vt : M.mem V T)
variable (nJ : Nonempty {x // N.mem x (j T)})
local_alias "A" => rt_model_l (j T) nJ
variable (CA : A.Models ZFC) (a : FullMap A M)
    (all : ∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x)

include seed cut sc crit rank vt all in
/-- A shared literal carrier with the actual pullback of the original
generic. Only the carrier belongs to Vδ; the original order need belong
only to T. Besides genericity the forcing quotients agree over their
entire common ground. -/
theorem realized_bounded_prefix_order_quotients
    {P R : M.Domain} (pv : M.mem P V) (rt : M.mem R T)
    {H : M.Domain → Prop} (gen : Generic_d M P R P H) :
    ∃ p r r' : A.Domain, p.val = j P ∧ r.val = j R ∧ r'.val = c R ∧
      a.map p = P ∧ a.map r' = R ∧
      (∀ x y, A.mem x p → A.mem y p → (Entry_d A x y r ↔ Entry_d A x y r')) ∧
      Generic_d A p r p (H ∘ a.map) ∧ Generic_d A p r' p (H ∘ a.map) ∧
      Miso_over_d (extension_l A (ZFC.models_zf_l CA) p r p (H ∘ a.map))
        (extension_l A (ZFC.models_zf_l CA) p r' p (H ∘ a.map))
        (Gval_d A p r p (H ∘ a.map)) (Gval_d A p r' p (H ∘ a.map)) := by
  let ZA := ZFC.models_zf_l CA
  have kA := ZF.modelsKP ZA
  have tt := v_transitive_l I rank
  have t' := v_transitive_l (kp_pair_l (ZF.modelsKP ZN))
    (Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rank)
  let inc : FullMap A N := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun x y =>
    ⟨fun h => ⟨⟨y,t' _ x.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨p,pc,ap⟩ := all P (tt _ vt _ pv)
  have pj := pc.trans (cut.fixed seed sc crit vt pv)
  let r : A.Domain := ⟨j R,(Elementary.mem seed.el R T).mpr rt⟩
  obtain ⟨r',rc,ar⟩ := all R rt
  have onCondition x (hx : A.mem x p) : x.val = j (a.map x) := by
    have xp : M.mem (a.map x) P := ap ▸ a.mem.mpr hx
    have xv := v_transitive_l I crit _ pv _ xp
    obtain ⟨y,yc,ya⟩ := all (a.map x) (tt _ vt _ xv)
    have yx := a.inj ya
    exact (congrArg (fun z : A.Domain => z.val) yx).symm.trans (yc.trans (cut.fixed seed sc crit vt xv))
  have into := image_entry_iff_l inc.map inc.inj inc.full (KP.exists_pair kA) ZN.1
  have out := image_entry_iff_l a.map a.inj a.full (KP.exists_pair kA) Z.1
  have edges (x y : A.Domain) (hx : A.mem x p) (hy : A.mem y p) :
      Entry_d A x y r ↔ Entry_d A x y r' := by
    apply (into x y r).trans
    change Entry_d N x.val y.val (j R) ↔ _
    rw [onCondition x hx,onCondition y hy]
    apply (Elementary.entry seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) (a.map x) (a.map y) R).trans
    rw [← ar]
    exact (out x y r').symm
  have lifted : Generic_d M (a.map p) (a.map r') (a.map p) H := by rw [ap,ar]; exact gen
  have gh := lifted.ground_pull_l kA Z.1 a.map a.inj a.full
  exact ⟨p,r,r',pj,rfl,rc,ap,ar,edges,(generic_order_l edges _).mpr gh,gh,extension_order_congr_l ZA edges⟩

#print axioms realized_bounded_prefix_order_quotients
end UltimateL.Intro.WeakCollapse
