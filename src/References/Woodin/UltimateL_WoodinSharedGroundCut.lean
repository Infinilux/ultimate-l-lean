import UltimateL_WoodinExactSupercompactCut
import UltimateL_CaptureProducts
import YesMetaZFC.SetTheory.Stationary.FullExtensionData

/-! # The common ground interval is fixed internally

Realize a target rank containing the seed collapse. The resulting
ground image of the actual collapse composes with the literal j-chart.
This composition is a ground-internal Mostowski map from a transitive
ground set, so it fixes that set. No external membership induction is
needed. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The realization of the copied pointwise seed collapse fixes every
point of the common ground interval, even for externally ill-founded
models. Quantifiers over the chart are over one actual set in M. -/
theorem realized_seed_copy_fixed
    {δ T X : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (cut : CutCopy M N T j s W π σ c)
    (inside : M.MemberSubset T X)
    (tr : N.TransitiveSet (j X))
    (hs : N.mem s (j X)) (hW : N.mem W (j X)) (hπ : N.mem π (j X))
    (nt : Nonempty {x // N.mem x (j X)})
    (k : FullMap (rt_model_l (j X) nt) M)
    {B chart : M.Domain} (fnJ : M.IsSetFunctionFromTo I chart X B)
    (rows : ∀ x (hx : M.mem x X),
      Rd_entry_d x (k.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart) :
    ∀ x (xt : M.mem x T), k.map ⟨c x,tr W hW (c x) (cut.inside xt)⟩ = x := by
  let A := rt_model_l (j X) nt
  let s₀ : A.Domain := ⟨s,hs⟩
  let W₀ : A.Domain := ⟨W,hW⟩
  let p₀ : A.Domain := ⟨π,hπ⟩
  let Jx (x : M.Domain) (hx : M.mem x X) : A.Domain :=
    ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩
  let Cx (x : M.Domain) (hx : M.mem x T) : A.Domain :=
    ⟨c x,tr W hW (c x) (cut.inside hx)⟩
  have en : Extensional A := by
    constructor
    intro a b same
    apply Subtype.ext
    apply ZN.1.eq_of_same_members
    intro z
    constructor
    · intro za
      exact (same ⟨z,tr a.val a.property z za⟩).mp za
    · intro zb
      exact (same ⟨z,tr b.val b.property z zb⟩).mpr zb
  have fsrc : Fn0_d s₀ W₀ p₀ := (rt_fn_l tr nt ZN.1 s₀ W₀ p₀).mpr cut.collapse.iso.function
  have fπ := fn0_function_l (ZF.modelsKP Z)
    ((fe_fn_image_l en Z.1 k.map k.inj k.full s₀ W₀ p₀).mp fsrc)
  have liftRow x (hx : M.mem x T) :
      Rd_entry_d (k.map (Jx x (inside x hx))) (k.map (Cx x hx)) (k.map p₀) := by
    obtain ⟨a,pair,pa⟩ := (rt_entry_l tr nt ZN.1 (Jx x (inside x hx)) (Cx x hx) p₀).mpr (cut.graph x hx)
    exact ⟨k.map a,image_kpair_l k.map k.full pair,k.mem.mpr pa⟩
  obtainₛ (point) f,ff,read := ⟪x ∈ T ↦ z ∈ (k.map W₀) |
      ∃ y, rd_entry0_sat_l(x,y,chart) ∧ rd_entry0_sat_l(y,z,⌜k.map p₀⌝ₛ)⟫ using I
  case value =>
    intro x hx
    have jrow := rows x (inside x hx)
    have ck := liftRow x hx
    exact ⟨k.map (Cx x hx),k.mem.mpr (cut.inside hx),⟨_,jrow,ck⟩,fun y out => by
      obtain ⟨v,xv,vy⟩ := out
      have eq := fnJ.1.2 x (k.map (Jx x (inside x hx))) v jrow xv
      exact fπ.1.2 _ (k.map (Cx x hx)) y ck (eq.symm ▸ vy)⟩
  have graph x (hx : M.mem x T) : Rd_entry_d x (k.map (Cx x hx)) f :=
    (read x _).mpr ⟨hx,_,rows x (inside x hx),liftRow x hx⟩
  have mapmem x y u v (xu : Rd_entry_d x u f) (yv : Rd_entry_d y v f) :
      M.mem x y ↔ M.mem u v := by
    have hx := ff.input_mem_of_pairMember xu
    have hy := ff.input_mem_of_pairMember yv
    obtain rfl := ff.1.2 x u _ xu (graph x hx)
    obtain rfl := ff.1.2 y v _ yv (graph y hy)
    exact (cut.mem hx hy).symm.trans (k.mem (x := Cx x hx) (a := Cx y hy)).symm
  have onto z (hz : M.mem z (k.map W₀)) : ∃ x, Rd_entry_d x z f := by
    obtain ⟨w,hw,eq⟩ := (k.full W₀ z).mp hz
    obtain ⟨x,xt,cx⟩ := (cut.image w.val).mp hw
    have e : Cx x xt = w := Subtype.ext cx
    exact ⟨x,(congrArg k.map e).trans eq ▸ graph x xt⟩
  have trans : M.TransitiveSet (k.map W₀) := by
    intro y hy z zy
    obtain ⟨a,ha,rfl⟩ := (k.full W₀ y).mp hy
    obtain ⟨b,hb,rfl⟩ := (k.full a z).mp zy
    exact k.mem.mpr (cut.collapse.transitive a.val ha b.val hb)
  let map : Mc_map_d T (k.map W₀) f := ⟨fn0_of_function_l (ZF.modelsKP Z) ff,onto,mapmem⟩
  intro x hx
  exact (mc_fixed_transitive_l (ZF.models_kpi_l Z) cut.source
    (fun _ h => h) hx (map.canonical_l (ZF.models_kpi_l Z) trans (graph x hx))).symm

#print axioms realized_seed_copy_fixed

end UltimateL.Intro.WeakCollapse
