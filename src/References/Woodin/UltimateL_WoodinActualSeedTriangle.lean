import UltimateL_WoodinSharedCutSelection
import UltimateL_WoodinCommonTail

/-! # A concrete actual seed comparison forcing square

Choose the one larger cut for the same fine seed, construct the
pointwise-collapse map on the source rank, and use its actual ground
realization to enter the common stage triangle. The outer generic is
on the original ground's literal forcing objects, not a free target
generic. No claim is made for forcing on the whole j-image. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim UltimateL.CoveringInternal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T S U : M.Domain} (h : FineNormal I δ T S U)
local_alias "N" => nu_structure_l I h.ultra.1 Z
local_alias "CN" => nu_models_zfc_l C h.ultra

/-- Given actual outer-generic H on a poset from a transitive ZFC rank,
construct the same-seed middle model, actual generic on it, and two
full value-preserving extension maps. This specializes the abstract
triangle to the literal ground interval; in particular the middle
realization does not rename the old forcing conditions. -/
theorem fine_seed_ground_forcing_triangle
    (high : UnboundedInaccessibles C) (sc : UltimateL.Intro.SupercompactAt I δ)
    {j : M.Domain → (N).Domain} {s : (N).Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (images : ∀ x, Nu_image_d I h.ultra.1 x (j x))
    (tT : M.TransitiveSet T) (nT : Nonempty {x // M.mem x T})
    (CD : (rt_model_l T nT).Models ZFC)
    {P R z : (rt_model_l T nT).Domain} (O : Cond_order_d (rt_model_l T nT) P R z)
    {H : M.Domain → Prop} (gen : Generic_d M P.val R.val z.val H) :
    let D := rt_model_l T nT
    let ZD := ZFC.models_zf_l CD
    ∃ (X : M.Domain) (nt : Nonempty {t // (N).mem t (j X)})
      (CE : (rt_model_l (j X) nt).Models ZFC)
      (b : FullMap D (rt_model_l (j X) nt)) (k : FullMap (rt_model_l (j X) nt) M),
      (∀ x, k.map (b.map x) = x.val) ∧
      let E := rt_model_l (j X) nt
      let ZE := ZFC.models_zf_l CE
      let K := H ∘ k.map
      let G := K ∘ b.map
      let A := extension_l D ZD P R z G
      let B := extension_l E ZE (b.map P) (b.map R) (b.map z) K
      let F := extension_l M Z (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H
      Generic_d D P R z G ∧ Generic_d E (b.map P) (b.map R) (b.map z) K ∧
      Em_generic_d b.map G = K ∧
      ∃ (i : FullMap A B) (r : FullMap B F),
        (∃ X, ∀ y, B.mem y X ↔ ∃ x, i.map x = y) ∧
        (∃ X, ∀ y, F.mem y X ↔ ∃ x, r.map x = y) ∧
        (∀ t x, Qval_d D P R z G t x → Qval_d E (b.map P) (b.map R) (b.map z) K (b.map t) (i.map x)) ∧
        ∀ t x, Qval_d E (b.map P) (b.map R) (b.map z) K t x →
          Qval_d M (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H (k.map t) (r.map x) := by
  intro D ZD
  obtain ⟨W,π,σ,c,cut,θ,X,reg,strong,xRank,tX,tr,hs,wX,pX,nt,B,chart,k,CE,trB,range,eqW,fn,row,fixed⟩ :=
    fine_seed_actual_shared_interval C h high sc seed images tT
  let E := rt_model_l (j X) nt
  let w : E.Domain := ⟨W,wX⟩
  let b : FullMap D E :=
    ⟨fun x => ⟨c x.val,tr W wX (c x.val) (cut.inside x.property)⟩,
      fun x y eq => Subtype.ext (cut.inj x.property y.property (congrArg Subtype.val eq)),
      fun x y => (cut.at_mem x.property y.val).trans
        ⟨fun ⟨z,zx,ez⟩ => ⟨⟨z,tT _ x.property _ zx⟩,zx,Subtype.ext ez⟩,
          fun ⟨z,zx,ez⟩ => ⟨z.val,zx,congrArg Subtype.val ez⟩⟩⟩
  have bRange : ∃ Y, ∀ y, E.mem y Y ↔ ∃ x, b.map x = y := by
    refine ⟨w,fun y => (cut.image y.val).trans ?_⟩
    exact ⟨fun ⟨x,xt,eq⟩ => ⟨⟨x,xt⟩,Subtype.ext eq⟩,
      fun ⟨x,eq⟩ => ⟨x.val,x.property,congrArg Subtype.val eq⟩⟩
  have comm x : k.map (b.map x) = x.val := fixed x.val x.property
  have g' : Generic_d M (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H := by
    rw [comm P,comm R,comm z]
    exact gen
  obtain ⟨gD,gE,filters,l,m,n,i,r,gl,gm,gn,ri,rr,ci,cr,vi,vr⟩ :=
    realized_stage_triangle ZD (ZFC.models_zf_l CE) Z b k bRange ⟨B,range⟩ O g'
  exact ⟨X,nt,CE,b,k,comm,gD,gE,filters,i,r,ri,rr,vi,vr⟩

#print axioms fine_seed_ground_forcing_triangle

end UltimateL.Intro.WeakCollapse
