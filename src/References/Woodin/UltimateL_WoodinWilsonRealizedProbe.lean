import UltimateL_WoodinCriticalStageJoin
import UltimateL_WoodinWilsonExactPair

/-! # Use the actual realized ground chart in a Wilson probe

The two lower forcing stages can be extensions of bounded ranks. The
chart is constructed by restricting the actual ground j-chart, then
taking its checked image in the common probe. Both signs are compared
with the same pair from the lower source rank; no branch chart is
assumed and no map on a full unbounded lower universe is required. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v a b d
variable {M : Structure.{u}} {N : Structure.{v}}
variable {A : Structure.{a}} {B : Structure.{b}} {D : Structure.{d}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
variable (CA : A.Models ZFC) (CB : B.Models ZFC) (CD : D.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "ZA" => ZFC.models_zf_l CA
local_alias "ZB" => ZFC.models_zf_l CB
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
variable {P U : A.Domain} (O : Cond_order_d A P U P) (i : FullMap A D)
variable {G : D.Domain → Prop} (g : Generic_d D (i.map P) (i.map U) (i.map P) G)
local_alias "E" => extension_l D ZD (i.map P) (i.map U) (i.map P) G
local_alias "ON" => image_cond_order_l (ZF.modelsKP ZA) ZD.1 i.map i.inj i.full O
local_alias "ZE" => preserves_zf_l ON ZD g
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)


section Chart
variable {E₀ : Structure.{d}}

-- Name-independent: this is just the chart constructed by restricting the
-- actual realized original-ground map, now for any actual common ambient.
theorem realized_seed_branch_chart
    (ZG : E₀.Models ZF) (a : FullMap A E₀) (ground : FullMap M E₀) (k : FullMap B E₀)
    {δ T₀ X₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed CM CN δ T₀ j s) (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T₀)
    (inside : M.MemberSubset T₀ X₀)
    (tr : N.TransitiveSet (j X₀)) (wX : N.mem W (j X₀))
    (nt : Nonempty {x // M.mem x T₀}) (nx : Nonempty {y // N.mem y (j X₀)})
    (real : FullMap (rt_model_l (j X₀) nx) M)
    (fixedGround : ∀ x (xt : M.mem x T₀), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (chartFn : M.IsSetFunctionFromTo I chart X₀ B₀)
    (chartRows : ∀ x (hx : M.mem x X₀),
      Rd_entry_d x (real.map ⟨j x,(Elementary.mem h.el x X₀).mpr hx⟩) chart)
    (p : FullMap (rt_model_l T₀ nt) A) (J : A.Domain → B.Domain)
    (left : ∀ x, a.map (p.map x) = ground.map x.val)
    (right : ∀ x, k.map (J (p.map x)) =
      ground.map (real.map ⟨j x.val,(Elementary.mem h.el x.val X₀).mpr (inside x.val x.property)⟩))
    {Y ω : (rt_model_l T₀ nt).Domain} (omegaBelow : M.mem ω.val δ) :
    a.map (p.map ω) = k.map (J (p.map ω)) ∧
      (∀ n, A.mem n (p.map ω) → a.map n = k.map (J n)) ∧
      ∃ f : E₀.Domain, E₀.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZG)) f
        (a.map (p.map Y)) (k.map (J (p.map Y))) ∧
        ∀ y, A.mem y (p.map Y) → Entry_d E₀ (a.map y) (k.map (J y)) f := by
  let jx (x : (rt_model_l T₀ nt).Domain) : (rt_model_l (j X₀) nx).Domain :=
    ⟨j x.val,(Elementary.mem h.el x.val X₀).mpr (inside x.val x.property)⟩
  have below x (hx : M.mem x.val V) :
      a.map (p.map x) = k.map (J (p.map x)) := by
    have eq : real.map (jx x) = x.val := by
      have he : jx x = (⟨c x.val,tr W wX (c x.val) (cut.inside x.property)⟩ :
          (rt_model_l (j X₀) nx).Domain) := Subtype.ext (cut.fixed h sc rank vt hx).symm
      exact (congrArg real.map he).trans (fixedGround x.val x.property)
    exact (left x).trans ((right x).trans (congrArg ground.map eq)).symm
  have omegaV := ZF.v_ordinal_mem_l I ZM rank omegaBelow
  have omegaEq := below ω omegaV
  have numEq m (hm : A.mem m (p.map ω)) :
      a.map m = k.map (J m) := by
    obtain ⟨x,hx,rfl⟩ := (p.full ω m).mp hm
    exact below x (v_transitive_l I rank ω.val omegaV x.val hx)
  obtain ⟨f,restr⟩ := ZF.exists_restriction ZM I chart Y.val
  let value (x : M.Domain) (xy : M.mem x Y.val) : M.Domain :=
    real.map (jx ⟨x,cut.source _ Y.property _ xy⟩)
  have row x (xy : M.mem x Y.val) : Rd_entry_d x (value x xy) f :=
    (restr.2 x _).mpr ⟨xy,chartRows x (inside _ (cut.source _ Y.property _ xy))⟩
  have memValue x (xy : M.mem x Y.val) : M.mem (value x xy) (real.map (jx Y)) := by
    apply (real.mem (x := jx ⟨x,cut.source _ Y.property _ xy⟩) (a := jx Y)).mpr
    exact (Elementary.mem h.el x Y.val).mpr xy
  have fn : M.IsSetFunctionFromTo I f Y.val (real.map (jx Y)) := by
    have unique x y z (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z f) : y = z :=
      chartFn.1.2 x y z ((restr.2 _ _).mp xy).2 ((restr.2 _ _).mp xz).2
    exact ⟨⟨restr.1,unique⟩,
      fun x => ⟨fun xy => ⟨value x xy,row x xy⟩,fun ⟨y,xy⟩ => ((restr.2 x y).mp xy).1⟩,
      fun x xy => ⟨value x xy,memValue x xy,row x xy⟩⟩
  have moved := image_function_l (hEN := ZG.1) (hPN := KP.exists_pair (ZF.modelsKP ZG))
    ground.map ground.inj ground.full fn
  have fn' : E₀.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZG)) (ground.map f) (a.map (p.map Y)) (k.map (J (p.map Y))) := by
    rw [left Y,right Y]
    exact moved
  refine ⟨omegaEq,numEq,ground.map f,fn',?_⟩
  intro y hy
  obtain ⟨x,xy,rfl⟩ := (p.full Y y).mp hy
  rw [left x,right x]
  exact (image_entry_iff_l ground.map ground.inj ground.full (KP.exists_pair (ZF.modelsKP ZM)) ZG.1 _ _ _).mp
    (row x.val xy)

#print axioms realized_seed_branch_chart
end Chart

include CB in
/-- An actual original-ground chart from the same seed suffices for
rank-local Wilson comparison in the common probe. Only the composed
checked diagrams are consumed; the closure outputs are the exact two
signs, not just agreement on old reals. -/
theorem wilson_pair_from_realized_seed_chart
    (n : FullMap D E) (ng : ∀ a, Gval_d D (i.map P) (i.map U) (i.map P) G a (n.map a))
    (ground : FullMap M E) (k : FullMap B E)
    {δ T₀ X₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed CM CN δ T₀ j s) (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T₀)
    (inside : M.MemberSubset T₀ X₀)
    (tr : N.TransitiveSet (j X₀)) (wX : N.mem W (j X₀))
    (nt : Nonempty {x // M.mem x T₀}) (nx : Nonempty {y // N.mem y (j X₀)})
    (real : FullMap (rt_model_l (j X₀) nx) M)
    (fixedGround : ∀ x (xt : M.mem x T₀), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (chartFn : M.IsSetFunctionFromTo I chart X₀ B₀)
    (chartRows : ∀ x (hx : M.mem x X₀),
      Rd_entry_d x (real.map ⟨j x,(Elementary.mem h.el x X₀).mpr hx⟩) chart)
    (p : FullMap (rt_model_l T₀ nt) A) (J : A.Domain → B.Domain) (el : Elementary A B J)
    (left : ∀ x, (i.composed n).map (p.map x) = ground.map x.val)
    (right : ∀ x, k.map (J (p.map x)) =
      ground.map (real.map ⟨j x.val,(Elementary.mem h.el x.val X₀).mpr (inside x.val x.property)⟩))
    {Y ω : (rt_model_l T₀ nt).Domain} (omegaBelow : M.mem ω.val δ)
    {μ R X H F T S : A.Domain}
    (count : ∃ x : Nat → D.Domain, Function.Surjective x)
    (stage : SetCoveredStage i μ) (inf : A.IsInfiniteCardinal IA (p.map ω) μ)
    (small : A.CardinalLessOrEqual IA P μ)
    (pair : GroundPair ZA (p.map ω) R X H (p.map Y) F T S)
    (cover : Cr_force_cover_d (M := A) P U (p.map ω) (p.map Y) F T S) :
    let e := i.composed n
    let low := fun (t : A.Domain) x => Tp_projection_d IE (e.map (p.map ω))
      (e.map (p.map ω)) (e.map (p.map Y)) (e.map F) (e.map t) x
    let high := fun (t : A.Domain) x => Tp_projection_d IE (k.map (J (p.map ω)))
      (k.map (J (p.map ω))) (k.map (J (p.map Y))) (k.map (J F)) (k.map (J t)) x
    (∀ x, Fn0_d (e.map (p.map ω)) (e.map (p.map ω)) x →
      (high T x ↔ low T x) ∧ (high S x ↔ low S x)) ∧
      ∀ a, Fn0_d (p.map ω) (p.map ω) a →
        (high T (e.map a) ↔ A.mem a X) ∧ (high S (e.map a) ↔ ¬ A.mem a X) := by
  obtain ⟨om,num,f,fn,rows⟩ := realized_seed_branch_chart ZE (i.composed n) ground k h cut sc rank vt inside tr wX nt nx real
    fixedGround chartFn chartRows p J left right omegaBelow
  exact wilson_exact_pair_with_literal_chart CA CB CD i O g n ng k J el count stage inf small pair cover
    om num fn rows

#print axioms wilson_pair_from_realized_seed_chart

end UltimateL.Intro.WeakCollapse
