import UltimateL_WoodinHomStarEquality
import UltimateL_WoodinWilsonExactPair

/-! # Common checked Wilson birth trees over matched reals

A pair of actual prefix models can share the two checked birth trees.
Branches then compare by section-rank reflection in a common outer
model; no full-collapse pointclass or projected real set is assumed
to be shared. The corresponding target set is built by separation. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing UltimateL.CaptureModel
universe u v d

section Projection
variable {E : Structure.{u}} (C : E.Models ZFC) {D : Structure.{d}} (W : D.Models ZF)
variable (ι : FullMap E D)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include C W in
private theorem projection_reflects_from_shared_outside {w Ω H F T x : E.Domain} (hw : E.IsOmega w)
    (cart : E.IsCartesianProduct I H w Ω) (words : Fseq_space_d I w H F) (tree : Tree_d F T)
    (fx : Fn0_d w w x) :
    Tp_projection_d I w w H F T x ↔
      Tp_projection_d J (ι.map w) (ι.map w) (ι.map H) (ι.map F) (ι.map T) (ι.map x) :=
  ⟨Tp_projection_d.image_l Z W ι.map ι.inj ι.full cart,
    tp_projection_reflect_l Z W ι.map ι.inj ι.full hw
      (image_omega_kp_l ι.map ι.inj ι.full Z (ZF.modelsKP W) hw)
      (ZFC.dc_l I C hw) cart words tree (fn0_function_l (ZF.modelsKP Z) fx)⟩

end Projection

namespace OrdinaryMeasures
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U K' P' U' : M.Domain}
variable {G H : M.Domain → Prop}
variable (lo : Levy Z w δ K P U) (g : Generic_d M P U P G)
variable (lo' : Levy Z w δ K' P' U') (g' : Generic_d M P' U' P' H)
local_alias "E" => extension_l M Z P U P G
local_alias "E'" => extension_l M Z P' U' P' H
local_alias "CE" => preserves_zfc_l (Levy.poset Z lo) C g
local_alias "CF" => preserves_zfc_l (Levy.poset Z lo') C g'
local_alias "WE" => ZFC.models_zf_l CE
local_alias "WF" => ZFC.models_zf_l CF
local_alias "JE" => kp_pair_l (ZF.modelsKP WE)
local_alias "JF" => kp_pair_l (ZF.modelsKP WF)
variable (e : FullMap M E) (e' : FullMap M E')
variable (ge : ∀ z, Gval_d M P U P G z (e.map z))
variable (ge' : ∀ z, Gval_d M P' U' P' H z (e'.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e
local notation "Stage'" => OrdinaryHCStage (w:=w) (δ:=δ) C e'
variable {D : Structure.{d}} (ZD : D.Models ZF) (i : FullMap E D) (i' : FullMap E' D)

/-- The prefix comparison needs to preserve checks and the two
particular trees. It does not assume that real projections or
pointsets computed at the full stage agree. -/
def SharedCheckedBirth (s : Stage) (T S : s.model.Domain) : Prop :=
  ∃ t : Stage', ∃ k : FullMap s.model t.model, Elementary s.model t.model k.map ∧
    (∀ a, k.map (s.j.map a) = t.j.map a) ∧
    i.map (s.i.map T) = i'.map (t.i.map (k.map T)) ∧
    i.map (s.i.map S) = i'.map (t.i.map (k.map S))

include ZD in
/-- Both trees consist of checked finite words, so equality in the
common outer model follows from agreement on checks. No extra
comparison of the actual tree objects is needed. -/
theorem shared_checked_birth_of_prefix (s : Stage) (t : Stage')
    (k : FullMap s.model t.model) (el : Elementary s.model t.model k.map)
    (kcheck : ∀ a, k.map (s.j.map a) = t.j.map a)
    (checks : ∀ z, i.map (e.map z) = i'.map (e'.map z))
    {F : M.Domain} {T S : s.model.Domain}
    (ts : s.model.MemberSubset T (s.j.map F)) (ss : s.model.MemberSubset S (s.j.map F)) :
    SharedCheckedBirth C e e' i i' s T S := by
  let l := s.i.composed i
  let r := (k.composed t.i).composed i'
  have eq (U : s.model.Domain) (sub : s.model.MemberSubset U (s.j.map F)) :
      l.map U = r.map U := by
    have part z (zu : s.model.mem z U) : l.map z = r.map z := by
      obtain ⟨a,_,rfl⟩ := (s.j.full F z).mp (sub z zu)
      change i.map (s.i.map (s.j.map a)) = i'.map (t.i.map (k.map (s.j.map a)))
      rw [s.square,kcheck,t.square,checks]
    apply ZD.1.eq_of_same_members
    intro z
    exact (l.full U z).trans ((exists_congr fun x => and_congr_right fun xu => by
      rw [part x xu]).trans (r.full U z).symm)
  exact ⟨t,k,el,kcheck,eq T ts,eq S ss⟩

include lo' g' ge' in
/-- Two signs of the actual target tree pair give a genuine target
Wilson witness. Non-reals are excluded by making the new set a
separated subset of the target real set. -/
theorem target_birth_of_exact_signed_sections
    (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (t : Stage') {Ω Q F : M.Domain} (o : M.IsOrdinal Ω)
    (prod : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    {R₀ X T S : t.model.Domain} (subX : t.model.MemberSubset X R₀)
    (pair : GroundPair (ZFC.models_zf_l t.zfc) (t.j.map w) R₀ X (t.j.map Ω) (t.j.map Q) (t.j.map F) T S)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map δ) (t.j.map w)
      (t.j.map Q) (t.j.map F) T S)
    {R : E'.Domain} (baire : Baire_d JF (e'.map w) R)
    (exactPair : ∀ x, Fn0_d (e'.map w) (e'.map w) x →
      (Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map T) x ↔
        ¬ Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map S) x)) :
    ∃ A, HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e') A ∧
      ∀ x, E'.mem x A ↔ E'.mem x R ∧
        Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map T) x := by
  let ZF0 := WF
  let a := e'.map w
  let b := e'.map Q
  let f := e'.map F
  let z := t.i.map T
  obtainₛ A,read := ⟪x ∈ R | tp_projection_sat_l(a,a,b,f,z,x)⟫ using JF
  refine ⟨A,?_,read⟩
  let Zt := ZFC.models_zf_l t.zfc
  have ord := image_ordinal_l t.j.map t.j.inj t.j.full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP Zt)) o
  have pos x fx := projection_union_iff lo' g' ge' t hw wd reg sl prod words pair.2.2.2.1 (x:=x) fx
  have neg x fx := projection_union_iff lo' g' ge' t hw wd reg sl prod words pair.2.2.2.2.1 (x:=x) fx
  refine ⟨t,t.j.map Ω,t.j.map Q,t.j.map F,T,S,R₀,X,ord,subX,pair,
    fun B L sml po => (qComplements_iff B L _ _ _ _ _).mpr (force_complement t.zfc po pair (bound B L sml po)),?_,?_⟩
  · intro x
    constructor
    · intro xa
      obtain ⟨xr,xT⟩ := (read x).mp xa
      have fx := fn0_of_function_l (ZF.modelsKP WF) ((baire.2 x).mp xr)
      exact (pos x fx).mpr xT
    · intro xu
      obtain ⟨r,_,_,_,z,fz,eq,_⟩ := id xu
      have fx : Fn0_d (e'.map w) (e'.map w) x := eq ▸ r.square w ▸
        image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l r.zfc)) WF.1 r.i.map r.i.inj r.i.full fz
      exact (read x).mpr ⟨(baire.2 x).mpr (fn0_function_l (ZF.modelsKP WF) fx),(pos x fx).mp xu⟩
  · intro x fx
    have xr := (baire.2 x).mpr (fn0_function_l (ZF.modelsKP WF) fx)
    have hit := (read x).trans (and_iff_right xr)
    exact (not_congr hit).trans (((not_congr (exactPair x fx)).trans Classical.not_not).trans (neg x fx).symm)

include lo g lo' g' ge ge' ZD in
/-- Match an actual source member to an actual target member. Match
only the checked ground values, the two old birth trees, and the real
carrier. All branch and set comparisons are then derived. -/
theorem hom_star_transfer_of_shared_checked_births
    (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {R : E.Domain} {R' : E'.Domain} (baire : Baire_d JE (e.map w) R)
    (baire' : Baire_d JF (e'.map w) R') (re : i.map R = i'.map R')
    (checks : ∀ x, i.map (e.map x) = i'.map (e'.map x))
    (stages : ∀ (s : Stage) (F : M.Domain) (T S : s.model.Domain),
      s.model.MemberSubset T (s.j.map F) → s.model.MemberSubset S (s.j.map F) →
      SharedCheckedBirth C e e' i i' s T S)
    {A : E.Domain} (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ A' : E'.Domain, HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e') A' ∧ i.map A = i'.map A' := by
  obtain ⟨Ω,Q,F,o,prod,words,s,T,S,R₀,X,sub,pair,bound,sign⟩ :=
    old_alphabet_of_hom_star C lo g e ge hw wd reg sl hom
  obtain ⟨t,k,el,kcheck,eqT,eqS⟩ := stages s F T S pair.2.2.2.1.1 pair.2.2.2.2.1.1
  let Zs := ZFC.models_zf_l s.zfc
  let Zt := ZFC.models_zf_l t.zfc
  have pair' := elementary_ground_pair Zs Zt el pair
  have bc' := wilson_cover_below_elementary Zs Zt el bound
  simp only [kcheck] at pair' bc'
  have sub' := (image_subset_iff_l k.map k.inj k.full).mpr sub
  have p₁ := image_product_l (hEN:=WE.1) (hPN:=KP.exists_pair (ZF.modelsKP WE)) e.map e.inj e.full prod
  have p₂ := image_product_l (hEN:=WF.1) (hPN:=KP.exists_pair (ZF.modelsKP WF)) e'.map e'.inj e'.full prod
  have w₁ := image_fseq_l Z WE e.map e.inj e.full hw baire.1 words
  have w₂ := image_fseq_l Z WF e'.map e'.inj e'.full hw baire'.1 words
  have compare (U₁ : s.model.Domain) (U₂ : t.model.Domain) (t₁ : Tree_d (s.j.map F) U₁)
      (t₂ : Tree_d (t.j.map F) U₂) (eq : i.map (s.i.map U₁) = i'.map (t.i.map U₂))
      (x : E.Domain) (y : E'.Domain) (fx : Fn0_d (e.map w) (e.map w) x)
      (fy : Fn0_d (e'.map w) (e'.map w) y) (xy : i.map x = i'.map y) :
      Tp_projection_d JE (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map U₁) x ↔
        Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map U₂) y := by
    have tr₁ : Tree_d (e.map F) (s.i.map U₁) := s.square F ▸ image_tree_l s.i.map s.i.inj s.i.full t₁
    have tr₂ : Tree_d (e'.map F) (t.i.map U₂) := t.square F ▸ image_tree_l t.i.map t.i.inj t.i.full t₂
    have h₁ := projection_reflects_from_shared_outside CE ZD i baire.1 p₁ w₁ tr₁ fx
    rw [checks w,checks Q,checks F,eq,xy] at h₁
    exact h₁.trans (projection_reflects_from_shared_outside CF ZD i' baire'.1 p₂ w₂ tr₂ fy).symm
  have both x y fx fy xy :=
    And.intro (compare T (k.map T) pair.2.2.2.1 pair'.2.2.2.1 eqT x y fx fy xy)
      (compare S (k.map S) pair.2.2.2.2.1 pair'.2.2.2.2.1 eqS x y fx fy xy)
  have exactPair y (fy : Fn0_d (e'.map w) (e'.map w) y) :
      Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map (k.map T)) y ↔
        ¬ Tp_projection_d JF (e'.map w) (e'.map w) (e'.map Q) (e'.map F) (t.i.map (k.map S)) y := by
    have yr := (baire'.2 y).mpr (fn0_function_l (ZF.modelsKP WF) fy)
    obtain ⟨x,xr,xy⟩ := (i.full R (i'.map y)).mp (re.symm ▸ i'.mem.mpr yr)
    have fx := fn0_of_function_l (ZF.modelsKP WE) ((baire.2 x).mp xr)
    obtain ⟨p,n⟩ := both x y fx fy xy
    exact p.symm.trans ((sign x fx).1.trans (Classical.not_not.symm.trans
      (not_congr ((sign x fx).2.symm.trans n))))
  obtain ⟨A',birth,read⟩ := target_birth_of_exact_signed_sections C lo' g' e' ge' hw wd reg sl t
    o prod words sub' pair' bc' baire' exactPair
  have subA := hom_star_subset_baire C lo g e baire hom
  refine ⟨A',birth,ZD.1.eq_of_same_members _ _ fun z => ?_⟩
  constructor
  · intro za
    obtain ⟨x,xa,rfl⟩ := (i.full A z).mp za
    have xr := subA x xa
    obtain ⟨y,yr,xy⟩ := (i'.full R' (i.map x)).mp (re ▸ i.mem.mpr xr)
    have fx := fn0_of_function_l (ZF.modelsKP WE) ((baire.2 x).mp xr)
    have fy := fn0_of_function_l (ZF.modelsKP WF) ((baire'.2 y).mp yr)
    exact (i'.full A' _).mpr ⟨y,(read y).mpr
      ⟨yr,(both x y fx fy xy.symm).1.mp ((sign x fx).1.mpr xa)⟩,xy⟩
  · intro za
    obtain ⟨y,ya,rfl⟩ := (i'.full A' z).mp za
    obtain ⟨yr,yt⟩ := (read y).mp ya
    obtain ⟨x,xr,xy⟩ := (i.full R (i'.map y)).mp (re.symm ▸ i'.mem.mpr yr)
    have fx := fn0_of_function_l (ZF.modelsKP WE) ((baire.2 x).mp xr)
    have fy := fn0_of_function_l (ZF.modelsKP WF) ((baire'.2 y).mp yr)
    exact (i.full A _).mpr ⟨x,(sign x fx).1.mp ((both x y fx fy xy).1.mpr yt),xy⟩

/-- If the lower generic predicates agree, the two literal quotients
identify by that equality. Checked values agree by uniqueness of the
ground evaluation, not by a promise about the two upper embeddings. -/
private theorem same_checked_quotient {B U : M.Domain} {G₀ H₀ : M.Domain → Prop}
    (eq : G₀ = H₀) (O : Cond_order_d M B U B) (gen : Generic_d M B U B G₀)
    (j : FullMap M (extension_l M Z B U B G₀)) (k : FullMap M (extension_l M Z B U B H₀))
    (jg : ∀ z, Gval_d M B U B G₀ z (j.map z)) (kg : ∀ z, Gval_d M B U B H₀ z (k.map z)) :
    ∃ a : FullMap (extension_l M Z B U B G₀) (extension_l M Z B U B H₀),
      Elementary (extension_l M Z B U B G₀) (extension_l M Z B U B H₀) a.map ∧
      ∀ x, a.map (j.map x) = k.map x := by
  subst H₀
  refine ⟨FullMap.identity _,fun φ hc ρ η he => Formula.closed_env_l φ hc (funext he),?_⟩
  intro x
  exact (jg x).unique_l O Z gen (kg x)

include lo' g' ge' in
/-- Genuine source of the prefix alignment: agreement on the lower
carrier of a given actual source prefix constructs an actual target
prefix and its checked comparison, allowing different final generics. -/
theorem target_checked_prefix_of_equal_lower_filters (s : Stage)
    (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (ag : ∀ p, M.mem p s.P₀ → (G p ↔ H p)) :
    ∃ t : Stage', t.α = s.α ∧ ∃ k : FullMap s.model t.model,
      Elementary s.model t.model k.map ∧ ∀ x, k.map (s.j.map x) = t.j.map x := by
  have same : (fun p => M.mem p s.P₀ ∧ G p) = (fun p => M.mem p s.P₀ ∧ H p) := by
    funext p
    exact propext (and_congr_right fun inc => ag p inc)
  have equivalence p : (M.mem p s.P₀ ∧ G p) ↔ M.mem p s.P₀ ∧ H p :=
    Iff.of_eq (congrFun same p)
  obtain ⟨k,sq,_⟩ := literal_prefix C s.low lo' g' e' ge' s.gen s.j s.ground
    hw (od.mem s.lt) (od.transitive.memberSubset s.lt) equivalence
  let S (h : M.Domain → Prop) : Prop :=
    Generic_d M s.P₀ s.R₀ s.P₀ h ∧
      ∃ (a : FullMap M (extension_l M Z s.P₀ s.R₀ s.P₀ h))
        (b : FullMap (extension_l M Z s.P₀ s.R₀ s.P₀ h) E'),
        (∀ x, Gval_d M s.P₀ s.R₀ s.P₀ h x (a.map x)) ∧
        (∀ x, b.map (a.map x) = e'.map x)
  have src : S (fun p => M.mem p s.P₀ ∧ G p) := ⟨s.gen,s.j,k,s.ground,sq⟩
  obtain ⟨h,a,b,ar,br⟩ := (same ▸ src : S (fun p => M.mem p s.P₀ ∧ H p))
  let t : Stage' := ⟨s.α,s.lt,s.K₀,s.P₀,s.R₀,s.low,h,a,b,ar,br⟩
  exact ⟨t,rfl,same_checked_quotient C same (Levy.poset Z s.low) s.gen s.j a s.ground ar⟩


/-- This is a condition on actual prefix-model comparisons only. Its
definition contains no tree, no projected pointset, and no pointclass. -/
def AlignedCheckedPrefixes : Prop :=
  ∀ s : Stage, ∃ t : Stage', ∃ k : FullMap s.model t.model,
    Elementary s.model t.model k.map ∧ ∀ x, k.map (s.j.map x) = t.j.map x

include lo g lo' g' ge ge' ZD in
/-- Each actual source Γ-member has a target Γ-member with the same
image, obtained by interpreting its common checked birth pair. -/
theorem gamma_image_subset_of_aligned_checked_prefixes
    (count : ∃ n : Nat → M.Domain, Function.Surjective n) (pc : Wd_proper_d I)
    (sc : SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ : E.Domain} {R' Γ' : E'.Domain} (baire : Baire_d JE (e.map w) R)
    (baire' : Baire_d JF (e'.map w) R') (re : i.map R = i'.map R')
    (top : TopGamma (M:=E) (e.map w) R Γ) (top' : TopGamma (M:=E') (e'.map w) R' Γ')
    (check : ∀ x, i.map (e.map x) = i'.map (e'.map x))
    (stages : AlignedCheckedPrefixes C (w:=w) (δ:=δ) e e') :
    D.MemberSubset (i.map Γ) (i'.map Γ') := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible C sc
  intro z hz
  obtain ⟨A,ag,rfl⟩ := (i.full Γ z).mp hz
  have old := (hom_star_iff_mem_gamma C lo g e ge count pc sc hw wd baire top A).mpr ag
  have aligned (s : Stage) (F : M.Domain) (T S : s.model.Domain) (tF : s.model.MemberSubset T (s.j.map F))
      (sF : s.model.MemberSubset S (s.j.map F)) :
      SharedCheckedBirth C e e' i i' s T S := by
    obtain ⟨t,k,el,names⟩ := stages s
    exact shared_checked_birth_of_prefix C e e' ZD i i' s t k el names check tF sF
  obtain ⟨B,bh,eq⟩ := hom_star_transfer_of_shared_checked_births C lo g lo' g' e e' ge ge'
    ZD i i' hw wd reg sl baire baire' re check aligned old
  exact (i'.full Γ' _).mpr ⟨B,
    (hom_star_iff_mem_gamma C lo' g' e' ge' count pc sc hw wd baire' top' B).mp bh,eq.symm⟩

include lo g lo' g' ge ge' ZD in
/-- Prefix model correspondence in both directions, together with the
matched actual reals, identifies the internally existing Γ sets.
Neither equality of these sets nor a weak-sealing trace is assumed. -/
theorem gamma_images_eq_of_aligned_checked_prefixes
    (count : ∃ n : Nat → M.Domain, Function.Surjective n) (pc : Wd_proper_d I)
    (sc : SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ : E.Domain} {R' Γ' : E'.Domain} (baire : Baire_d JE (e.map w) R)
    (baire' : Baire_d JF (e'.map w) R') (re : i.map R = i'.map R')
    (top : TopGamma (M:=E) (e.map w) R Γ) (top' : TopGamma (M:=E') (e'.map w) R' Γ')
    (check : ∀ x, i.map (e.map x) = i'.map (e'.map x))
    (stages : AlignedCheckedPrefixes C (w:=w) (δ:=δ) e e')
    (stages' : AlignedCheckedPrefixes C (w:=w) (δ:=δ) e' e) :
    i.map Γ = i'.map Γ' := by
  apply ZD.1.eq_of_same_members
  intro z
  exact ⟨gamma_image_subset_of_aligned_checked_prefixes C lo g lo' g' e e' ge ge' ZD i i'
      count pc sc hw wd baire baire' re top top' check stages z,
    gamma_image_subset_of_aligned_checked_prefixes C lo' g' lo g e' e ge' ge ZD i' i
      count pc sc hw wd baire' baire re.symm top' top (fun x => (check x).symm) stages' z⟩


end OrdinaryMeasures
#print axioms OrdinaryMeasures.shared_checked_birth_of_prefix
#print axioms OrdinaryMeasures.target_checked_prefix_of_equal_lower_filters
#print axioms OrdinaryMeasures.gamma_image_subset_of_aligned_checked_prefixes
#print axioms OrdinaryMeasures.gamma_images_eq_of_aligned_checked_prefixes
#print axioms OrdinaryMeasures.target_birth_of_exact_signed_sections
#print axioms OrdinaryMeasures.hom_star_transfer_of_shared_checked_births
end UltimateL.Intro.WeakCollapse
