import UltimateL_WoodinPersistentForcingCover

/-! Wilson's bounded-pair input for the ordinary collapse. The same
stage actually contains the trees, computes their old traces, correctly
reads every original full-collapse real, and forces coverage for every
internally small forcing in that stage. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section Images
variable {D : Structure.{v}} {N : Structure.{u}} (W : N.Models ZF)
    (j : FullMap M D) (k l : FullMap D N)
include W in
private theorem tree_image_agrees {F : M.Domain} {T : D.Domain} (tree : Tree_d (j.map F) T)
    (comp : ∀ z, k.map (j.map z) = l.map (j.map z)) : k.map T = l.map T := by
  apply W.1.eq_of_same_members; intro x
  have eq a (ha : D.mem a T) : k.map a = l.map a := by
    obtain ⟨z,_,rfl⟩ := (j.full F a).mp (tree.1 a ha)
    exact comp z
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := (k.full T x).mp h
    exact (eq a ha).symm ▸ l.mem.mpr ha
  · intro h
    obtain ⟨a,ha,rfl⟩ := (l.full T x).mp h
    exact (eq a ha) ▸ k.mem.mpr ha
end Images

variable {w β δ Kb Pb Ub K P U : M.Domain} {G : M.Domain → Prop} (hi : Levy Z w δ K P U)
    (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P U P G x (e.map x))

include hi g eg in
private theorem actual_stage_maps (mid : Levy Z w β Kb Pb Ub) (hw : M.IsOmega w)
    (ob : M.IsOrdinal β) (bd : M.MemberSubset β δ) :
    let H := fun p => M.mem p Pb ∧ G p
    let N := extension_l M Z Pb Ub Pb H
    Generic_d M Pb Ub Pb H ∧ ∃ (jb : FullMap M N) (ib : FullMap N E),
      (∀ x, Gval_d M Pb Ub Pb H x (jb.map x)) ∧ (∀ x, ib.map (jb.map x) = e.map x) := by
  intro H N
  obtain ⟨F,reg,edge⟩ := initial_embedding C mid hi ob bd hw
  have eq : Pull_generic_d M F G = H := by
    funext p; apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,s⟩ := (edge p q).mp pq; ⟨hp,s.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have h : Generic_d M Pb Ub Pb H := eq ▸ reg_generic_l (Levy.poset Z mid) (Levy.poset Z hi) Z reg g
    (reg.pull_inhabited_l (Levy.poset Z mid) Z g)
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨k,ck,kf,ki⟩ := check_map_l (Levy.poset Z mid) Z h hp
  let jb : FullMap M N := ⟨k,ki,kf⟩
  have bg x : Gval_d M Pb Ub Pb H x (jb.map x) := (gval_check_map_l (Levy.poset Z mid) Z h hp k ck x (k x)).mpr rfl
  obtain ⟨ib,sq,_⟩ := literal_prefix C mid hi g e eg h jb bg hw ob bd (fun _ => Iff.rfl)
  exact ⟨h,jb,ib,bg,sq⟩

include eg in
/-- From proper-class Woodins and an arbitrary UB set in the ordinary
inaccessible full collapse, obtain a *single* proper bounded stage and
pair satisfying the actual WilsonCoverBelow assertion. No weak-tree
representation, name, persistent cut, upper chart, or small forcing
cover is an input. This does not supply the later supercompact chart. -/
theorem ordinary_wilson_bounded_pair
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (pc : Wd_proper_d I) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {R A : E.Domain} (real : Baire_d J (e.map w) R) (sub : E.MemberSubset A R)
    (ub : UniversalBaire (M := E) (e.map w) R A) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ β, M.mem β δ ∧ ∃ Kb Pb Ub, ∃ mid : Levy Z w β Kb Pb Ub,
        let H := fun p => M.mem p Pb ∧ G p
        let N := extension_l M Z Pb Ub Pb H
        ∃ h : Generic_d M Pb Ub Pb H, ∃ (jb : FullMap M N) (ib : FullMap N E),
          let ZN := preserves_zf_l (Levy.poset Z mid) Z h
          (∀ x, Gval_d M Pb Ub Pb H x (jb.map x)) ∧ (∀ x, ib.map (jb.map x) = e.map x) ∧
          ∃ T S R₀ X, GroundPair ZN (jb.map w) R₀ X (jb.map Ω) (jb.map Q) (jb.map F) T S ∧
            (∀ x, Fn0_d (jb.map w) (jb.map w) x → (N.mem x X ↔ E.mem (ib.map x) A)) ∧
            (∀ x, Fn0_d (e.map w) (e.map w) x →
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (ib.map T) x ↔ E.mem x A) ∧
              (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (ib.map S) x ↔ ¬ E.mem x A)) ∧
            WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZN)) (jb.map δ) (jb.map w)
              (jb.map Q) (jb.map F) T S := by
  obtain ⟨Ω,Q,F,ord,q,f,α,ad,Ka,Pa,Ua,lo,ha,ja,ia,ag,asq,T,S,_,_,pair,_,signs,β,bd,ab,Kb,Pb,Ub,mid,st⟩ :=
    ordinary_bounded_persistent_pair C hi g e eg pc hw wd reg sl real sub ub
  obtain ⟨hb,jb,ib,bg,bsq⟩ := actual_stage_maps C hi g e eg mid hw (sl.1.1.mem bd) (sl.1.1.transitive.memberSubset bd)
  obtain ⟨_,r,edge⟩ := initial_embedding C lo mid (sl.1.1.mem ad) ab hw
  have eq p : (M.mem p Pa ∧ G p) ↔ (M.mem p Pa ∧ M.mem p Pb ∧ G p) :=
    ⟨fun ⟨hp,gp⟩ => ⟨hp,(r.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1,gp⟩,fun ⟨hp,_,gp⟩ => ⟨hp,gp⟩⟩
  obtain ⟨m,mfix,keep⟩ := literal_prefix C lo mid hb jb bg ha ja ag hw (sl.1.1.mem ad) ab eq
  obtain ⟨_,_,_,tr,ts,_⟩ := pair
  have ext z : (m.composed ib).map (ja.map z) = ia.map (ja.map z) :=
    (congrArg ib.map (mfix z)).trans ((bsq z).trans (asq z).symm)
  have tEq : ib.map (m.map T) = ia.map T := tree_image_agrees ZE ja (m.composed ib) ia tr ext
  have sEq : ib.map (m.map S) = ia.map S := tree_image_agrees ZE ja (m.composed ib) ia ts ext
  have tb := mfix F ▸ image_tree_l m.map m.inj m.full tr
  have sb := mfix F ▸ image_tree_l m.map m.inj m.full ts
  have ZN := preserves_zf_l (Levy.poset Z mid) Z hb
  have CN := preserves_zfc_l (Levy.poset Z mid) C hb
  have wh := image_omega_kp_l jb.map jb.inj jb.full Z (ZF.modelsKP ZN) hw
  have qq := image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) jb.map jb.inj jb.full q
  have ff := image_fseq_l Z ZN jb.map jb.inj jb.full hw wh f
  obtain ⟨r₀,x₀,gr,trace⟩ := ground_trace_of_signed_images CN ZE ib wh qq ff tb sb
    (by simpa only [bsq,tEq,sEq] using signs)
  have cover := wilson_cover_of_persistence C mid hi hb ja jb bg m mfix keep count hw wd bd reg sl q f tb sb st
  exact ⟨Ω,Q,F,ord,q,f,β,bd,Kb,Pb,Ub,mid,hb,jb,ib,bg,bsq,m.map T,m.map S,r₀,x₀,gr,trace,
    (by simpa only [tEq,sEq] using signs),cover⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
