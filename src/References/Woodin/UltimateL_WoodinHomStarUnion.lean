import UltimateL_WoodinWilsonBoundedPair
import UltimateL_WoodinDerivedHCUnion

/-! Wilson, Definition 1.1: take the union of the canonical interpretations
of a bounded-stage pointset over all later proper initial collapses.
Interstage maps evaluate the very same forcing names. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} {C : M.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P U P G
variable {e : FullMap M E}
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- Transition at two actual heights, preserving *each individual name*. -/
def SameStageNames (s t : Stage) (f : FullMap s.model t.model) : Prop :=
  (∀ z, f.map (s.j.map z) = t.j.map z) ∧ ∀ x τ,
    Qval_d M s.P₀ s.R₀ s.P₀ (fun p => M.mem p s.P₀ ∧ G p) τ x →
      Qval_d M t.P₀ t.R₀ t.P₀ (fun p => M.mem p t.P₀ ∧ G p) τ (f.map x)

private theorem same_names_between (s t : Stage) (oδ : M.IsOrdinal δ) (hw : M.IsOmega w)
    (le : M.MemberSubset s.α t.α) : ∃ f : FullMap s.model t.model, SameStageNames s t f := by
  obtain ⟨_,emb,edge⟩ := initial_embedding C s.low t.low (oδ.mem s.lt) le hw
  apply literal_prefix C s.low t.low t.gen t.j t.ground s.gen s.j s.ground hw (oδ.mem s.lt) le
  intro p
  exact ⟨fun ⟨hp,gp⟩ => ⟨hp,(emb.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1,gp⟩,
    fun ⟨hp,_,gp⟩ => ⟨hp,gp⟩⟩

private theorem maps_on_checked_subsets (s t : Stage) (ZE : E.Models ZF)
    (f : FullMap s.model t.model) (checks : ∀ z, f.map (s.j.map z) = t.j.map z)
    {B : M.Domain} {x : s.model.Domain} (sub : s.model.MemberSubset x (s.j.map B)) :
    t.i.map (f.map x) = s.i.map x := by
  have same z (hz : s.model.mem z x) : t.i.map (f.map z) = s.i.map z := by
    obtain ⟨a,_,rfl⟩ := (s.j.full B z).mp (sub z hz)
    exact (congrArg t.i.map (checks a)).trans ((t.square a).trans (s.square a).symm)
  apply ZE.1.eq_of_same_members
  intro y
  exact ((f.composed t.i).full x y).trans ((exists_congr fun z => and_congr_right fun hz => by
    change (t.i.map (f.map z) = y) ↔ _
    rw [same z hz]).trans (s.i.full x y).symm)

private theorem real_moves (s t : Stage) (ZE : E.Models ZF)
    (f : FullMap s.model t.model) (checks : ∀ z, f.map (s.j.map z) = t.j.map z)
    {x : s.model.Domain} (fx : Fn0_d (s.j.map w) (s.j.map w) x) :
    Fn0_d (t.j.map w) (t.j.map w) (f.map x) ∧ t.i.map (f.map x) = s.i.map x := by
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I w w
  have box := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    s.j.map s.j.inj s.j.full prod
  refine ⟨checks w ▸ image_fn0_weak_l (ZF.modelsKP W) (ZFC.models_zf_l t.zfc).1 f.map f.inj f.full fx,
    maps_on_checked_subsets s t ZE f checks (B:=B) (fun a ha => ?_)⟩
  exact (box a).mpr (fx.1 a ha)

variable {K : M.Domain} (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (eg : ∀ x, Gval_d M P U P G x (e.map x))

include hi g eg in
/-- Every original full real is caught at or above any specified birth
stage, without assuming a particular copy of the intermediate models. -/
theorem real_after_stage (s : Stage) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {x : E.Domain}
    (fx : Fn0_d (e.map w) (e.map w) x) :
    ∃ t : Stage, M.MemberSubset s.α t.α ∧ ∃ y, Fn0_d (t.j.map w) (t.j.map w) y ∧ t.i.map y = x := by
  obtain ⟨α,ad,Ka,Pa,Ua,lo,h,j,i,jg,sq,_,y,_,_,fy,eq⟩ :=
    capture_at_inaccessible C hi g e eg hw wd reg sl fx
  let a : Stage := ⟨α,ad,Ka,Pa,Ua,lo,h,j,i,jg,sq⟩
  by_cases le : M.MemberSubset s.α a.α
  · exact ⟨a,le,y,fy,eq⟩
  · have rev : M.MemberSubset a.α s.α := by
      rcases sl.1.1.compare_eq_l Z.1 s.lt a.lt with eq | lt | gt
      · exact (le (fun _ h => eq ▸ h)).elim
      · exact (le ((sl.1.1.mem a.lt).transitive.memberSubset lt)).elim
      · exact (sl.1.1.mem s.lt).transitive.memberSubset gt
    obtain ⟨f,chk,_⟩ := same_names_between a s sl.1.1 hw rev
    obtain ⟨fn,comm⟩ := real_moves a s ZE f chk fy
    exact ⟨s,fun _ h => h,f.map y,fn,comm.trans eq⟩

/-- An actual union of tree projections. The tree and its alphabet may
be new in the birth stage. The comparison carries its old names, and
a real in the union has a branch inside a later proper stage (not
merely in the final collapse). -/
def StageProjectionUnion (s : Stage) (Q F T : s.model.Domain) (x : E.Domain) : Prop :=
  ∃ t : Stage, M.MemberSubset s.α t.α ∧ ∃ f : FullMap s.model t.model, SameStageNames s t f ∧
    ∃ y, Fn0_d (t.j.map w) (t.j.map w) y ∧ t.i.map y = x ∧
      Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
        (f.map Q) (f.map F) (f.map T) y

/-- Wilson's bounded-pair witness for a member of the derived pointclass.
The internal lower trace and complementing pair come from one actual
stage. Positivity and negativity are literal unions of their canonical
interpretations, not assertions about a single final tree. -/
def HomStarWitness (A : E.Domain) : Prop :=
  ∃ s : Stage, ∃ Ω Q F T S R₀ X : s.model.Domain,
    s.model.IsOrdinal Ω ∧ s.model.MemberSubset X R₀ ∧
    GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X Ω Q F T S ∧
    (∀ P₁ U₁, s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) P₁ (s.j.map δ) →
      Cond_order_d s.model P₁ U₁ P₁ → QComplements (M:=s.model) P₁ U₁ (s.j.map w) Q F T S) ∧
    (∀ x, E.mem x A ↔ StageProjectionUnion s Q F T x) ∧
    (∀ x, Fn0_d (e.map w) (e.map w) x → (¬ E.mem x A ↔ StageProjectionUnion s Q F S x))


include hi g in
private theorem projection_at_stage (s t : Stage) (f : FullMap s.model t.model) (names : SameStageNames s t f)
    (hw : M.IsOmega w) {Ω Q F : M.Domain} (q : M.IsCartesianProduct I Q w Ω)
    (words : Fseq_space_d I w Q F) {T : s.model.Domain} (tree : Tree_d (s.j.map F) T)
    {y : t.model.Domain} (fy : Fn0_d (t.j.map w) (t.j.map w) y) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
      (f.map (s.j.map Q)) (f.map (s.j.map F)) (f.map T) y ↔
    Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) (t.i.map y) := by
  let W := ZFC.models_zf_l t.zfc
  have w₁ := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
  have w₂ := image_omega_kp_l t.i.map t.i.inj t.i.full W (ZF.modelsKP ZE) w₁
  have q₁ := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) t.j.map t.j.inj t.j.full q
  have f₁ := image_fseq_l Z W t.j.map t.j.inj t.j.full hw w₁ words
  have tr := names.1 F ▸ image_tree_l f.map f.inj f.full tree
  have eqT := maps_on_checked_subsets s t ZE f names.1 tree.1
  have law :
      Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (t.j.map w) (t.j.map w)
        (t.j.map Q) (t.j.map F) (f.map T) y ↔
      Tp_projection_d J (t.i.map (t.j.map w)) (t.i.map (t.j.map w)) (t.i.map (t.j.map Q))
        (t.i.map (t.j.map F)) (t.i.map (f.map T)) (t.i.map y) :=
    ⟨Tp_projection_d.image_l W ZE t.i.map t.i.inj t.i.full q₁,
      tp_projection_reflect_l W ZE t.i.map t.i.inj t.i.full w₁ w₂
        (ZFC.dc_l (kp_pair_l (ZF.modelsKP W)) t.zfc w₁) q₁ f₁ tr (fn0_function_l (ZF.modelsKP W) fy)⟩
  simpa only [names.1,t.square,eqT] using law

include hi g eg in
/-- For a tree on an old finite-word alphabet, its full projection is
literally the union of its projections at all proper stages from its
birth onward, on original full reals including those new over birth. -/
theorem projection_union_iff (s : Stage) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {Ω Q F : M.Domain} (q : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    {T : s.model.Domain} (tree : Tree_d (s.j.map F) T) {x : E.Domain} (fx : Fn0_d (e.map w) (e.map w) x) :
    StageProjectionUnion s (s.j.map Q) (s.j.map F) T x ↔
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) x := by
  constructor
  · rintro ⟨t,_,f,names,y,fy,rfl,branch⟩
    exact (projection_at_stage hi g s t f names hw q words tree fy).mp branch
  · intro branch
    obtain ⟨t,le,y,fy,rfl⟩ := real_after_stage hi g eg s hw wd reg sl fx
    obtain ⟨f,names⟩ := same_names_between s t sl.1.1 hw le
    exact ⟨t,le,f,names,y,fy,rfl,(projection_at_stage hi g s t f names hw q words tree fy).mpr branch⟩

include hi g eg in
/-- In the ordinary inaccessible collapse of a countable model with
proper-class Woodins, each fully universally Baire set is represented
by a Wilson derived-class witness in the sense of Definition 1.1.
The single pair from the chosen prefix is forced complementary for
*every* internally small poset; the signed unions are calculated on
the actual generic. This is one inclusion, not the opposite inclusion
or closure under definability in the derived model. -/
theorem hom_star_of_full_ub (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {R A : E.Domain} (real : Baire_d J (e.map w) R) (sub : E.MemberSubset A R)
    (ub : UniversalBaire (M:=E) (e.map w) R A) : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  obtain ⟨Ω,Q,F,ord,q,f,β,bd,Kb,Pb,Ub,mid,h,j,i,jg,sq,T,S,R₀,X,pair,_,signs,cov⟩ :=
    ordinary_wilson_bounded_pair C hi g e eg count pc hw wd reg sl real sub ub
  let s : Stage := ⟨β,bd,Kb,Pb,Ub,mid,h,j,i,jg,sq⟩
  let W := ZFC.models_zf_l s.zfc
  let IP := kp_pair_l (ZF.modelsKP W)
  have ord' := image_ordinal_l s.j.map s.j.inj s.j.full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) ord
  obtainₛ X',cut := ⟪x ∈ R₀ | x ∈ X⟫ using IP
  have pair' : GroundPair W (s.j.map w) R₀ X' (s.j.map Ω) (s.j.map Q) (s.j.map F) T S := by
    obtain ⟨re,cp,fs,tr,ts,rd⟩ := pair
    refine ⟨re,cp,fs,tr,ts,fun y fy => ?_⟩
    have eq : s.model.mem y X' ↔ s.model.mem y X := (cut y).trans
      (and_iff_right ((re.2 y).mpr (fn0_function_l (ZF.modelsKP W) fy)))
    exact ⟨(rd y fy).1.trans eq.symm,(rd y fy).2.trans (not_congr eq.symm)⟩
  have pos := fun x (fx : Fn0_d (e.map w) (e.map w) x) =>
    (projection_union_iff hi g eg s hw wd reg sl q f pair.2.2.2.1 fx).trans (signs x fx).1
  have neg := fun x (fx : Fn0_d (e.map w) (e.map w) x) =>
    (projection_union_iff hi g eg s hw wd reg sl q f pair.2.2.2.2.1 fx).trans (signs x fx).2
  refine ⟨s,s.j.map Ω,s.j.map Q,s.j.map F,T,S,R₀,X',ord',fun y hy => ((cut y).mp hy).1,pair',
    fun p u small po => (qComplements_iff p u _ _ _ _ _).mpr (force_complement s.zfc po pair' (cov p u small po)),?_,
    fun x fx => (neg x fx).symm⟩
  intro x
  constructor
  · intro hx
    exact (pos x (fn0_of_function_l (ZF.modelsKP ZE) ((real.2 x).mp (sub x hx)))).mpr hx
  · intro hU
    obtain ⟨t,_,_,_,y,fy,eq,_⟩ := id hU
    have fx : Fn0_d (e.map w) (e.map w) x := eq ▸ t.square w ▸
      image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)) ZE.1 t.i.map t.i.inj t.i.full fy
    exact (pos x fx).mp hU

#print axioms projection_union_iff
#print axioms hom_star_of_full_ub
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
