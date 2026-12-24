import UltimateL_WoodinGHSteelAlignedSymmetric
import UltimateL_WoodinGHSteelCofinalProjection

/-! # Exact shared real points on each actual bounded stage

The common raw-tower/product-collapse comparison does not identify
real points by an arbitrary choice of a name. We recover the full map
of each bounded forcing extension from its actual generic trace and
prove its real agrees with the literal collapsed raw-limit real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
variable (pack : GhSteelMatchedSymmetricCollapse C h)
local_alias "N" => cr_structure_l C h
local_alias "ZN" => ZFC.models_zf_l (cr_models_zfc_l C h)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (ft_order_l Z h.carrier h.order) Z h.generic
local_alias "j" => ghSteelCofinalImage C h
local_alias "F" => pack.outer
local_alias "Cut" => rt_model_l pack.rawCut pack.nonemptyCut
local_alias "ZC" => ZFC.models_zf_l pack.native
local_alias "S" => Cr_stage_m Z w η

noncomputable abbrev GhSteelStageExtension (s : S) :=
  extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)

noncomputable def ghSteelStageToOuterNatMap : FullMap M F := pack.e.composed pack.j

set_option maxHeartbeats 2900000 in
/-- Explicitly recover the actual bounded filter inside the common
ambient and collapse its own forcing extension there. -/
theorem gh_steel_stage_extension_in_common (s : S) :
    ∃ v : FullMap (GhSteelStageExtension C (G := G) s) F,
      ∀ p, Acc M.mem p → v.map ((ghSteelCofinalStage C h s).e.map p) =
        pack.j.map (pack.e.map p) := by
  let q := ghSteelCofinalStage C h s
  let i := ghSteelStageToOuterNatMap C h pack
  obtain ⟨Ht,hits,_⟩ := h.generic.value_set_l Z (ft_order_l Z h.carrier h.order) pack.e.map pack.checked
  let ρ : Env F 1 := ⟨fun _ => pack.j.map Ht,fun _ => pack.j.map Ht⟩
  let pred : UnarySchema 1 := { code := closedₛ (.mem .newest (.bound 1) : Formula 1 2) }
  obtain ⟨H,read⟩ := ZF.separation_exists_d pack.zouter pred ρ (i.map s.conditions)
  have whole (x : F.Domain) : F.mem x (pack.j.map Ht) ↔ ∃ p, G p ∧ i.map p = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (pack.j.full Ht x).mp hx
      obtain ⟨p,hp,rfl⟩ := (hits y).mp hy
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact pack.j.mem.mpr ((hits _).mpr ⟨p,hp,rfl⟩)
  have small (x : F.Domain) : F.mem x H ↔ ∃ p, (M.mem p s.conditions ∧ G p) ∧ i.map p = x := by
    refine (read x).trans ?_
    change F.mem x (i.map s.conditions) ∧ F.mem x (pack.j.map Ht) ↔ _
    constructor
    · rintro ⟨hx,hg⟩
      obtain ⟨p,hp,rfl⟩ := (i.full s.conditions x).mp hx
      obtain ⟨p',hg',eq⟩ := (whole (i.map p)).mp hg
      exact ⟨p,⟨hp,i.inj eq ▸ hg'⟩,rfl⟩
    · rintro ⟨p,⟨hp,hg⟩,rfl⟩
      exact ⟨i.mem.mpr hp,(whole _).mpr ⟨p,hg,rfl⟩⟩
  obtain_dep ⟨v,vi,vf,fix⟩ := cs_generic_image_l Z pack.zouter (ct_order_l Z s.carrier s.order)
    (h.low_generic_l C s) i.map i.inj i.full small
  exact ⟨⟨v,vi,vf⟩,fix q.e.map q.ground⟩

private theorem gh_steel_common_cut_trans : N.TransitiveSet pack.rawCut := by
  let σ : Env M 1 := ⟨fun _ => W,fun _ => W⟩
  let τ : Env N 1 := ⟨fun _ => pack.rawCut,fun _ => pack.rawCut⟩
  let φ : Formula 1 1 := Formula.isTransitive .newest
  exact (Formula.satisfies_isTransitive_iff τ .newest).mp
    ((cr_ground_elementary_l C h φ (by simp -implicitDefEqProofs [φ,Formula.isTransitive,Definitional.Formula.FreeClosed]) σ τ (fun _ => pack.rawCutImage)).mp
      ((Formula.satisfies_isTransitive_iff σ .newest).mpr (v_transitive_l I h.rank)))

private def ghSteelCommonCutInclusion : FullMap Cut N := by
  refine ⟨Subtype.val,fun _ _ => Subtype.ext,fun a x => ⟨?_,?_⟩⟩
  · intro hx
    let q : Cut.Domain := ⟨x,gh_steel_common_cut_trans C h pack a.val a.property x hx⟩
    exact ⟨q,hx,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact hq

private theorem gh_steel_common_cut_omega : pack.rawOmega.val = j w :=
  gh_steel_cofinal_image_unique C h pack.rawOmegaImage

private noncomputable def ghSteelCommonCutNat (n : M.Domain) (hn : M.mem n w) : Cut.Domain :=
  ⟨j n,gh_steel_common_cut_trans C h pack pack.rawOmega.val pack.rawOmega.property _ (by
    rw [gh_steel_common_cut_omega C h pack]
    exact (gh_steel_cofinal_mem C h).mpr hn)⟩

set_option maxHeartbeats 4300000 in
private theorem gh_steel_common_cut_nat (n : M.Domain) (hn : M.mem n w) (wf : Acc M.mem n) :
    pack.lift.map (ghSteelCommonCutNat C h pack n hn) = pack.e.map n := by
  induction wf with
  | intro n children ih =>
    let p := ghSteelCommonCutNat C h pack n hn
    have pn : Cut.mem p pack.rawOmega := by
      change N.mem (j n) pack.rawOmega.val
      rw [gh_steel_common_cut_omega C h pack]
      exact (gh_steel_cofinal_mem C h).mpr hn
    apply ZE.1.eq_of_same_members
    intro x
    refine ((pack.lift.full p x).trans ?_).trans (pack.e.full n x).symm
    constructor
    · rintro ⟨q,hq,rfl⟩
      have qω := (pack.cutBaire.1.isOrdinal (ZF.modelsKP ZC)).transitive p pn q hq
      have qraw : N.mem q.val (j w) := by
        rw [← gh_steel_common_cut_omega C h pack]
        exact qω
      obtain ⟨a,ha,eq⟩ := (gh_steel_cofinal_nat_members C h q.val).mp qraw
      have aq : q = ghSteelCommonCutNat C h pack a ha := Subtype.ext eq.symm
      have an : M.mem a n := (gh_steel_cofinal_mem C h).mp (by
        change N.mem q.val (j n) at hq
        rw [eq]
        exact hq)
      exact ⟨a,an,(ih a an ha).symm.trans (congrArg pack.lift.map aq).symm⟩
    · rintro ⟨a,ha,rfl⟩
      have aw := (h.omega.isOrdinal (ZF.modelsKP Z)).transitive n hn a ha
      exact ⟨ghSteelCommonCutNat C h pack a aw,(gh_steel_cofinal_mem C h).mpr ha,ih a ha aw⟩

set_option maxHeartbeats 6800000 in
/-- A bounded-stage point and its raw-limit representative have
literally the same real graph in the common collapse. This is not
merely an equality of their types or of digits with chosen finite
length. -/
theorem gh_steel_matched_stage_real (std : Acc M.mem w) (s : S)
    (v : FullMap (GhSteelStageExtension C (G := G) s) F)
    (commute : ∀ p, Acc M.mem p → v.map ((ghSteelCofinalStage C h s).e.map p) = pack.j.map (pack.e.map p))
    {R : M.Domain} (real : Baire_d I w R)
    {y : (cr_stage_structure C h s).Domain} {x : Cut.Domain}
    (yr : (cr_stage_structure C h s).mem y ((ghSteelCofinalStage C h s).j R))
    (xr : Cut.mem x pack.rawReals) (same : cr_stage_map_l C h s y = x.val) :
    v.map ((ghSteelCofinalStage C h s).i.map y) = pack.j.map (pack.lift.map x) := by
  let p := ghSteelCofinalStage C h s
  let D := GhSteelStageExtension C (G := G) s
  let i := ghSteelStageToOuterNatMap C h pack
  let cut := ghSteelCommonCutInclusion C h pack
  let ZD := preserves_zf_l (ct_order_l Z s.carrier s.order) Z (h.low_generic_l C s)
  let Zs := ZFC.models_zf_l (ft_models_zfc_l C h.omega s.rank
    (Ct_carrier_d.refines_l I s.carrier) s.order (h.low_generic_l C s))
  obtain ⟨we,fix⟩ := copy_omega C s.order (h.low_generic_l C s) h.omega
    (h.woodin _ _ s.edge) s.rank s.carrier p
  have baire := countable_reals C s.order (h.low_generic_l C s) h.omega
    (h.woodin _ _ s.edge) s.rank s.carrier p real
  have fy : Fn0_d (p.e.map w) (p.e.map w) (p.i.map y) :=
    we ▸ fn0_of_function_l (ZF.modelsKP ZD) ((baire.2 _).mp (p.i.mem.mpr yr))
  have fx : Fn0_d (pack.e.map w) (pack.e.map w) (pack.lift.map x) :=
    pack.cutOmega ▸ (rq_fn_image_l ZC ZE pack.lift.map pack.lift.inj pack.lift.full _ _ _).mp
      (fn0_of_function_l (ZF.modelsKP ZC) ((pack.cutBaire.2 x).mp xr))
  have graph (a b : M.Domain) (ha : M.mem a w) (hb : M.mem b w) :
      Rd_entry_d (p.e.map a) (p.e.map b) (p.i.map y) ↔
        Rd_entry_d (pack.e.map a) (pack.e.map b) (pack.lift.map x) := by
    have left := image_entry_iff_l p.i.map p.i.inj p.i.full (KP.exists_pair (ZF.modelsKP Zs)) ZD.1
      (p.j a) (p.j b) y
    rw [fix ⟨a,ha⟩,fix ⟨b,hb⟩] at left
    have middle := gh_steel_cofinal_entries C h s (p.j a) (p.j b) y
    rw [gh_steel_cofinal_constant C h,gh_steel_cofinal_constant C h,same] at middle
    let a₀ := ghSteelCommonCutNat C h pack a ha
    let b₀ := ghSteelCommonCutNat C h pack b hb
    have cutrow := image_entry_iff_l cut.map cut.inj cut.full (KP.exists_pair (ZF.modelsKP ZC)) ZN.1 a₀ b₀ x
    have right := image_entry_iff_l pack.lift.map pack.lift.inj pack.lift.full
      (KP.exists_pair (ZF.modelsKP ZC)) ZE.1 a₀ b₀ x
    rw [show pack.lift.map a₀ = pack.e.map a from gh_steel_common_cut_nat C h pack a ha (std.inv ha),
      show pack.lift.map b₀ = pack.e.map b from gh_steel_common_cut_nat C h pack b hb (std.inv hb)] at right
    exact left.symm.trans (middle.trans (cutrow.symm.trans right))
  have read : Fn_read_d pack.e.map p.e.map (p.i.map y) (pack.lift.map x) := by
    intro a b
    constructor
    · intro ab
      obtain ⟨u,hu,rfl⟩ := (pack.e.full w a).mp (fx.bound_l ab).1
      obtain ⟨t,ht,rfl⟩ := (pack.e.full w b).mp (fx.bound_l ab).2
      exact ⟨u,t,rfl,rfl,(graph u t hu ht).mpr ab⟩
    · rintro ⟨a,b,rfl,rfl,ab⟩
      exact (graph a b (p.e.mem.mp (fy.bound_l ab).1) (p.e.mem.mp (fy.bound_l ab).2)).mp ab
  have typed t (ht : E.mem t (pack.lift.map x)) : ∃ a b, KPair_d E t a b := by
    obtain ⟨a,_,b,_,pair⟩ := fx.1 t ht
    exact ⟨a,b,pair⟩
  have named := read.background_image_l pack.j.map pack.j.full typed
  exact gh_steel_real_rows_equal pack.zouter p.e v i.map
    (fun n hn => commute n (std.inv hn)) fy
    ((rq_fn_image_l ZE pack.zouter pack.j.map pack.j.inj pack.j.full _ _ _).mp fx) named

private theorem gh_steel_stage_real_in_raw {R : M.Domain} (real : Baire_d I w R)
    {x : Cut.Domain} (xr : Cut.mem x pack.rawReals) : N.mem x.val (j R) := by
  let c := ghSteelCommonCutInclusion C h pack
  have f := fn0_of_function_l (ZF.modelsKP ZC) ((pack.cutBaire.2 x).mp xr)
  have fx := (rq_fn_image_l ZC ZN c.map c.inj c.full _ _ _).mp f
  have eq : c.map pack.rawOmega = j w := gh_steel_common_cut_omega C h pack
  exact ((gh_steel_cofinal_baire C h real).2 x.val).mpr
    (fn0_function_l (ZF.modelsKP ZN) (eq ▸ fx))

private theorem gh_steel_checked_projection_image
    {D : Structure.{u}} (CD : D.Models ZFC) (ZF₀ : F.Models ZF)
    (k : FullMap M D) (l : FullMap D F)
    {Γ Q T X : M.Domain} (prod : M.IsCartesianProduct I Q w Γ)
    (words : Fseq_space_d I w Q X) (tree : Tree_d X T)
    {x : D.Domain} (real : Fn0_d (k.map w) (k.map w) x) :
    let ZD := ZFC.models_zf_l CD
    let i := k.composed l
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZD)) (k.map w) (k.map w) (k.map Q) (k.map X) (k.map T) x ↔
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZF₀)) (i.map w) (i.map w) (i.map Q)
        (i.map X) (i.map T) (l.map x) := by
  let ZD := ZFC.models_zf_l CD
  let kd := ZF.modelsKP ZD
  have wh := image_omega_kp_l k.map k.inj k.full Z kd h.omega
  have wF := image_omega_kp_l l.map l.inj l.full ZD (ZF.modelsKP ZF₀) wh
  have pq := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair kd) k.map k.inj k.full prod
  have space := image_fseq_l Z ZD k.map k.inj k.full h.omega wh words
  have tr := image_tree_l k.map k.inj k.full tree
  exact ⟨Tp_projection_d.image_l ZD ZF₀ l.map l.inj l.full pq,
    tp_projection_reflect_l ZD ZF₀ l.map l.inj l.full wh wF
      (ZFC.dc_l (kp_pair_l kd) CD wh) pq space tr (fn0_function_l kd real)⟩

local_alias "H" => extension_l M Z pack.carrier pack.order pack.carrier pack.collapse
local_alias "CH" => preserves_zfc_l (pack.product.order_l Z) C pack.gen
local_alias "ZH" => ZFC.models_zf_l CH
local_alias "IH" => kp_pair_l (ZF.modelsKP ZH)

private theorem gh_steel_collapse_reals_are_reals (std : Acc M.mem w)
    {x : H.Domain} (xr : H.mem x pack.collapseReals) :
    Fn0_d (pack.k.map w) (pack.k.map w) x := by
  let c := pack.lift.composed pack.j
  obtain ⟨z,hz,zx⟩ := (c.full pack.rawReals (pack.l.map x)).mp
    (pack.sameRealSet ▸ pack.l.mem.mpr xr)
  have refine := (rq_fn_image_l ZC pack.zouter c.map c.inj c.full _ _ _).mp
    (fn0_of_function_l (ZF.modelsKP ZC) ((pack.cutBaire.2 z).mp hz))
  apply (rq_fn_image_l ZH pack.zouter pack.l.map pack.l.inj pack.l.full _ _ _).mpr
  have we : c.map pack.rawOmega = pack.l.map (pack.k.map w) :=
    (congrArg pack.j.map pack.cutOmega).trans (pack.sameChecks w std).symm
  rw [← we,← zx]
  exact refine

set_option maxHeartbeats 8000000 in
/-- The actual symmetric-collapse copies of the fixed tree pair read
the same two signs as the fixed ground set's raw constant image.
Here the shared real is a literal point of the symmetric real union,
and the outer comparison can have additional reals. -/
theorem gh_steel_matched_signed_parameter_rows {R B κ Q X T U₀ : M.Domain}
    (pair : GroundPair Z w R B κ Q X T U₀)
    (cover : ∀ s : S, Cr_force_cover_d (M:=M) s.conditions s.relation w Q X T U₀)
    (std : Acc M.mem w) (aQ : Acc M.mem Q) (aX : Acc M.mem X) (aT : Acc M.mem T) (aU : Acc M.mem U₀)
    {b₀ x₀ : Cut.Domain} (bimage : b₀.val = j B) (xr : Cut.mem x₀ pack.rawReals)
    {x : H.Domain} (xH : H.mem x pack.collapseReals) (eq : pack.j.map (pack.lift.map x₀) = pack.l.map x) :
    let hit := fun t => Tp_projection_d IH (pack.k.map w) (pack.k.map w)
      (pack.k.map Q) (pack.k.map X) (pack.k.map t) x
    (hit T ↔ Cut.mem x₀ b₀) ∧ (hit U₀ ↔ ¬ Cut.mem x₀ b₀) := by
  have rawR := gh_steel_stage_real_in_raw C h pack pair.1 xr
  obtain ⟨s,y,sy⟩ := cr_stage_cover_l C h x₀.val
  let p := ghSteelCofinalStage C h s
  have yr : (cr_stage_structure C h s).mem y (p.j R) :=
    (cr_stage_mem_l C h s y (p.j R)).mp (by rw [gh_steel_cofinal_constant C h,sy]; exact rawR)
  obtain ⟨v,comm⟩ := gh_steel_stage_extension_in_common C h pack s
  have realEq := (gh_steel_matched_stage_real C h pack std s v comm pair.1 yr xr sy).trans eq
  have row := gh_steel_cofinal_stage_row C h pair s (cover s) y yr
  let Ds := GhSteelStageExtension C (G := G) s
  let os := ct_order_l Z s.carrier s.order
  let cs := preserves_zfc_l os C (h.low_generic_l C s)
  let zs := preserves_zf_l os Z (h.low_generic_l C s)
  obtain ⟨we,_⟩ := copy_omega C s.order (h.low_generic_l C s) h.omega
    (h.woodin _ _ s.edge) s.rank s.carrier p
  have bs := countable_reals C s.order (h.low_generic_l C s) h.omega
    (h.woodin _ _ s.edge) s.rank s.carrier p pair.1
  have fy : Fn0_d (p.e.map w) (p.e.map w) (p.i.map y) :=
    we ▸ fn0_of_function_l (ZF.modelsKP zs) ((bs.2 _).mp (p.i.mem.mpr yr))
  have fx := gh_steel_collapse_reals_are_reals C h pack std xH
  obtain ⟨_,prod,words,tT,tU,_⟩ := pair
  have align t (atree : Acc M.mem t) (tree : Tree_d X t) :
      Tp_projection_d IH (pack.k.map w) (pack.k.map w) (pack.k.map Q) (pack.k.map X)
        (pack.k.map t) x ↔
      Tp_projection_d (kp_pair_l (ZF.modelsKP zs)) (p.e.map w) (p.e.map w) (p.e.map Q) (p.e.map X)
        (p.e.map t) (p.i.map y) := by
    have hi := gh_steel_checked_projection_image C h pack CH pack.zouter pack.k pack.l prod words tree fx
    have lo := gh_steel_checked_projection_image C h pack cs pack.zouter p.e v prod words tree fy
    have same p₁ (wf : Acc M.mem p₁) : (p.e.composed v).map p₁ = (pack.k.composed pack.l).map p₁ :=
      (comm p₁ wf).trans (pack.sameChecks p₁ wf).symm
    refine hi.trans ?_
    rw [← same w std,← same Q aQ,← same X aX,← same t atree,← realEq]
    exact lo.symm
  have mem : N.mem (cr_stage_map_l C h s y) (j B) ↔ Cut.mem x₀ b₀ := by rw [sy,←bimage]; rfl
  exact ⟨(align T aT tT).trans (row.1.trans mem),(align U₀ aU tU).trans (row.2.trans (not_congr mem))⟩

set_option maxHeartbeats 8500000 in
/-- Recover the literal positive subset of the symmetric real union,
and the exact sign of its complement, for one fixed parameter. The
result proves equality to the actual cofinal image of that parameter
in the common collapse; the equality is not an input. -/
theorem gh_steel_construct_matched_signed_parameter {R B κ Q X T U₀ : M.Domain}
    (pair : GroundPair Z w R B κ Q X T U₀)
    (cover : ∀ s : S, Cr_force_cover_d (M:=M) s.conditions s.relation w Q X T U₀)
    (std : Acc M.mem w) (aQ : Acc M.mem Q) (aX : Acc M.mem X) (aT : Acc M.mem T) (aU : Acc M.mem U₀)
    (inW : M.mem B W) (subR : M.MemberSubset B R) :
    ∃ b₀ : Cut.Domain, ∃ B' : H.Domain, b₀.val = j B ∧
      pack.j.map (pack.lift.map b₀) = pack.l.map B' ∧
      (∀ x, H.mem x B' ↔ H.mem x pack.collapseReals ∧
        Tp_projection_d IH (pack.k.map w) (pack.k.map w) (pack.k.map Q)
          (pack.k.map X) (pack.k.map T) x) ∧
      ∀ x, H.mem x pack.collapseReals →
        (Tp_projection_d IH (pack.k.map w) (pack.k.map w) (pack.k.map Q) (pack.k.map X)
          (pack.k.map U₀) x ↔ ¬ H.mem x B') := by
  let u := pack.k.map w
  let q := pack.k.map Q
  let d := pack.k.map X
  let t := pack.k.map T
  let Rt := pack.collapseReals
  let Baire := pack.rawReals
  let c := pack.lift.composed pack.j
  let z := ZH
  let J := IH
  obtainₛ B', sep := ⟪x ∈ Rt | tp_projection_sat_l(u,u,q,d,t,x)⟫ using J
  have bW : N.mem (j B) pack.rawCut :=
    (cr_image_member_l C h (gh_steel_cofinal_image C h B) pack.rawCutImage).mpr inW
  let b₀ : Cut.Domain := ⟨j B,bW⟩
  have atX (x : H.Domain) (xr : H.mem x pack.collapseReals) :
      ∃ y : Cut.Domain, Cut.mem y Baire ∧ c.map y = pack.l.map x ∧
        (H.mem x B' ↔ Cut.mem y b₀) ∧
        (Tp_projection_d IH u u q d (pack.k.map U₀) x ↔ ¬ H.mem x B') := by
    obtain ⟨y,hy,yx⟩ := (c.full Baire (pack.l.map x)).mp (pack.sameRealSet ▸ pack.l.mem.mpr xr)
    have signed := gh_steel_matched_signed_parameter_rows C h pack pair cover std aQ aX aT aU
      (b₀ := b₀) rfl hy xr yx
    have pos := (sep x).trans ((and_congr_right fun _ => signed.1))
    have read : H.mem x B' ↔ Cut.mem y b₀ := pos.trans ⟨And.right,fun h => ⟨xr,h⟩⟩
    exact ⟨y,hy,yx,read,signed.2.trans (not_congr read.symm)⟩
  have below : Cut.MemberSubset b₀ Baire := by
    intro y hy
    have byR : N.mem y.val (j R) := by
      let ρ : Env M 2 := ⟨fun i => [B,R].get i,fun _ => B⟩
      let σ : Env N 2 := image_env_l j ρ
      let φ := Formula.subset (.bound (0 : Fin 2)) (.bound 1)
      have closed : φ.FreeClosed := (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩
      have law := (Formula.satisfies_subset_iff σ (.bound 0) (.bound 1)).mp
        ((cr_ground_elementary_l C h φ closed ρ σ
          (fun i => gh_steel_cofinal_image C h (ρ.bound i))).mp
            ((Formula.satisfies_subset_iff ρ (.bound 0) (.bound 1)).mpr subR))
      exact law _ hy
    let inc := ghSteelCommonCutInclusion C h pack
    have realRaw := (gh_steel_cofinal_baire C h pair.1).2 y.val |>.mp byR
    have we : inc.map pack.rawOmega = j w := gh_steel_common_cut_omega C h pack
    have fy := (rq_fn_image_l ZC ZN inc.map inc.inj inc.full _ _ _).mpr
      (we.symm ▸ fn0_of_function_l (ZF.modelsKP ZN) realRaw)
    exact (pack.cutBaire.2 y).mpr (fn0_function_l (ZF.modelsKP ZC) fy)
  have equal : c.map b₀ = pack.l.map B' := pack.zouter.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (c.full b₀ y).mp hy
      have rx := below x hx
      obtain ⟨v,hv,vx⟩ := (pack.l.full Rt (c.map x)).mp (pack.sameRealSet.symm ▸ c.mem.mpr rx)
      obtain ⟨x',_,xv,good,_⟩ := atX v hv
      have eq := c.inj (xv.trans vx)
      exact vx ▸ pack.l.mem.mpr (good.mpr (eq.symm ▸ hx))
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (pack.l.full B' y).mp hy
      obtain ⟨v,_,vx,good,_⟩ := atX x ((sep x).mp hx).1
      exact (c.full b₀ _).mpr ⟨v,good.mp hx,vx⟩
  exact ⟨b₀,B',rfl,equal,sep,fun x hx => (atX x hx).choose_spec.2.2.2⟩

#print axioms gh_steel_construct_matched_signed_parameter
#print axioms gh_steel_stage_extension_in_common
#print axioms gh_steel_matched_stage_real
end UltimateL.Intro.RankMarker
