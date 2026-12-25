import UltimateL_WoodinBoundedHomReturn
import UltimateL_WoodinNumberedSmallProbes
import UltimateL_PrelimChoose

/-!
# The actual parameter singleton belongs to the bounded Hom pointclass

At any stage containing x the singleton is the projection of the
prefixes of one diagonal branch. The same computation is valid on
every real of every member-full outer model. Applying the numbered
tree construction at a regular cardinal above the collapse height
produces one pair working for all small forcing probes. No regularity
or strong-limit assumption on the collapse height is used here.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u v
variable {M : Structure.{u}}

section Singleton
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem one_path_projects {w Q F T q x : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w Q F) (fq : M.IsSetFunctionFromTo I q w Q)
    (left : M.IsLeftFunctionProjection I x q w w)
    (read : ∀ r, M.mem r T ↔ M.mem r F ∧ M.MemberSubset r q) (y : M.Domain) :
    Tp_projection_d I w w Q F T y ↔ y = x := by
  constructor
  · rintro ⟨b,fb,branch,proj⟩
    have eq : b = q := by
      apply (fn0_of_function_l (ZF.modelsKP Z) fb).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) fq)
      intro n nw
      obtain ⟨m,sm,mw⟩ := hw.1.2 n nw
      obtain ⟨r,rf,res,_⟩ := ds_prefix_l I Z hw fb mw
      have hr := branch r ((space r).mpr ⟨m,mw,rf⟩) ((ds_restrict_iff_l I rf fb.1).mp res)
      obtain ⟨a,_,na⟩ := fb.2.2 n nw
      obtain ⟨p,pair,hp⟩ := (res.2 n a).mpr ⟨sm.predecessor_mem,na⟩
      exact ⟨a,na,p,pair,((read r).mp hr).2 p hp⟩
    subst b
    apply (fn0_of_function_l (ZF.modelsKP Z) proj.1).ext_l Z.1
      (fn0_of_function_l (ZF.modelsKP Z) left.1)
    intro n nw
    obtain ⟨a,_,na⟩ := proj.1.2.2 n nw
    exact ⟨a,na,(left.2 n a).mpr ((proj.2 n a).mp na)⟩
  · rintro rfl
    exact ⟨q,fq,fun r rF rq => (read r).mpr ⟨rF,rq⟩,left⟩

theorem singleton_tree (w x : M.Domain) (hw : M.IsOmega w) (fx : Fn0_d w w x) :
    ∃ Q F T, M.IsCartesianProduct I Q w w ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y ↔ y = x) ∧
      ∀ (D : Structure.{v}) (W : D.Models ZF) (i : FullMap M D) (y : D.Domain),
        Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (i.map w) (i.map w)
          (i.map Q) (i.map F) (i.map T) y ↔ y = i.map x := by
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx fx
  obtainₛ T,read := ⟪s ∈ F | s ⊆ q⟫
  have left : M.IsLeftFunctionProjection I x q w w := by
    refine ⟨fn0_function_l (ZF.modelsKP Z) fx,fun n a => ⟨?_,?_⟩⟩
    · intro na
      obtain ⟨u,aa⟩ := (I).total a a
      exact ⟨u,a,(zip n u).mpr ⟨a,a,na,na,aa⟩,aa⟩
    · rintro ⟨u,c,h,ac⟩
      obtain ⟨b,d,nb,_,bd⟩ := (zip n u).mp h
      exact (kpair_injective_l M bd ac).1 ▸ nb
  have fn := fn0_function_l (ZF.modelsKP Z) fq
  have tree : Tree_d F T := ⟨fun r rt => ((read r).mp rt).1,fun r rt s sf sr =>
    (read s).mpr ⟨sf,fun a ha => ((read r).mp rt).2 a (sr a ha)⟩⟩
  refine ⟨Q,F,T,pair,words,tree,one_path_projects Z hw words fn left read,?_⟩
  intro D W i y
  let J := kp_pair_l (ZF.modelsKP W)
  have wn := image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP W) hw
  have fs := image_fseq_l Z W i.map i.inj i.full hw wn words
  have fn' : D.IsSetFunctionFromTo J (i.map q) (i.map w) (i.map Q) :=
    image_function_l i.map i.inj i.full fn
  obtain ⟨d,l⟩ := tp_left_l I Z pair
  have code := (l.projection_l I Z fn).mpr left
  have left' := ((l.image_l Z W i.map i.inj i.full).projection_l J W fn').mp
    (image_fseq_recode_l Z W i.map i.inj i.full l.1 fn code)
  apply one_path_projects W wn fs fn' left' (y:=y)
  intro r
  constructor
  · intro hr
    obtain ⟨s,st,rfl⟩ := (i.full T r).mp hr
    obtain ⟨sf,sq⟩ := (read s).mp st
    exact ⟨i.mem.mpr sf,(image_subset_iff_l i.map i.inj i.full).mpr sq⟩
  · rintro ⟨rf,rq⟩
    obtain ⟨s,sf,rfl⟩ := (i.full F r).mp rf
    exact i.mem.mpr ((read s).mpr ⟨sf,(image_subset_iff_l i.map i.inj i.full).mp rq⟩)

#print axioms singleton_tree
end Singleton

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The pair is chosen before any forcing probe. The countability
hypothesis is that used in the project's forcing-completeness argument. -/
theorem singleton_small_pair (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w δ x : M.Domain} (hw : M.IsOmega w) (od : M.IsOrdinal δ) (wd : M.mem w δ)
    (fx : Fn0_d w w x) :
    ∃ Ω Q F T S, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧
      Fseq_space_d I w Q F ∧ Tree_d F T ∧ Tree_d F S ∧ SmallComplement Z δ w Q F T S ∧
      ∀ (D : Structure.{u}) (CD : D.Models ZFC) (i : FullMap M D) (y : D.Domain),
        Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) (i.map w) (i.map w)
          (i.map Q) (i.map F) (i.map T) y ↔ y = i.map x := by
  obtain ⟨Q,F,T,pair,words,tree,read,outside⟩ := singleton_tree.{u,u} Z w x hw fx
  obtain ⟨R,real⟩ := baire_exists_l I Z hw
  obtain ⟨A,one⟩ := KP.exists_pair (ZF.modelsKP Z) x x
  have base (y : M.Domain) (_ : Fn0_d w w y) :
      Tp_projection_d I w w Q F T y ↔ M.mem y A :=
    (read y).trans ((one y).trans or_self_iff).symm
  have ww : M.CardinalLessOrEqual I w w := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have qs := ZF.infinite_product_l I Z hw ⟨ZF.omega_cardinal_l I Z hw,ww⟩ ww ww pair
  obtain ⟨d,di⟩ := ZF.countable_fseq_l I Z hw qs words
  obtain ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I tree.1
  obtain ⟨h,num⟩ := ZF.exists_compositionInjection Z I ai di
  obtain ⟨κ,dk,reg⟩ := UltimateL.Prelim.regular_above C hw od wd
  have wk := reg.isCardinal.1.transitive δ dk w wd
  obtain ⟨Ω,Y,W,B,L,oo,ground,comp,upper⟩ :=
    fixed_numbered_pair_for_all_small_probes C count hw wk reg real pair words tree num base
  refine ⟨Ω,Y,W,B,L,oo,ground.2.1,ground.2.2.1,ground.2.2.2.1,ground.2.2.2.2.1,?_,?_⟩
  · intro P U small pos
    apply comp P U _ pos
    obtain ⟨z,zi⟩ := small.1
    obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset dk)
    refine ⟨ZF.exists_compositionInjection Z I zi fi,?_⟩
    intro eq
    obtain ⟨r,ri⟩ := eq.symm Z I
    exact ZF.cardinal_not_le_member_l I Z reg.isCardinal dk
      (ZF.exists_compositionInjection Z I ri.1 zi)
  · intro D CD i y
    exact ((upper D CD i).1 y).trans (outside D (ZFC.models_zf_l CD) i y)

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C g
local_alias "ZE" => ZFC.models_zf_l CE
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi g eg in
/-- Every real in the actual union supplies its own singleton parameter
at a genuine proper stage. No reverse map from the ground to N is used. -/
theorem rstar_singleton_birth (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (od : M.IsOrdinal δ) (wd : M.mem w δ) {x A : E.Domain}
    (born : StandardRStar Z w δ P U G x) (one : ∀ y, E.mem y A ↔ y = x) :
    RStarHomBirth C hi g (e:=e) A := by
  obtain ⟨s,_⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg hw od wd
  obtain ⟨t,_,b,bf,eq⟩ := (standard_after_iff C hi g eg hw od s x).mp born
  let W := ZFC.models_zf_l t.zfc
  have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
  have td := image_ordinal_l t.j.map t.j.inj t.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) od
  obtain ⟨enum,onto⟩ := count
  have cnt := extension_countable_l (B:=t.P₀) (R:=t.R₀) (z:=t.P₀)
    (G:=fun p => M.mem p t.P₀ ∧ G p) Z enum onto
  obtain ⟨Ω,Q,F,T,S,oo,cp,fs,tr,op,comp,all⟩ :=
    singleton_small_pair t.zfc cnt tw td (t.j.mem.mpr wd) bf
  refine ⟨t,Ω,Q,F,T,S,oo,cp,fs,tr,op,comp,?_⟩
  intro y
  have read := all E CE t.i y
  rw [t.square,eq] at read
  rw [one,read]
  exact ⟨fun e' => ⟨e'.symm ▸ born,e'⟩,And.right⟩

#print axioms singleton_small_pair
#print axioms rstar_singleton_birth
end UltimateL.Intro.WeakCollapse.ProductLevy
