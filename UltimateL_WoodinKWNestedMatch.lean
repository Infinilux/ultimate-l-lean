import UltimateL_WoodinKWSeedCopy

/-! Embedding the ground into a real model whose *pointclass* contains
its generator.  The nested L(A,R) is identified onto the original model;
nothing here asserts that the larger L(Gamma,R) itself equals the ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {N : Structure.{0}} (W : N.Models ZF)

include W in
theorem gh_kw_nested_match (j : FullMap N M) (im : Im_d j.map)
    {A R S : N.Domain} (a : Seed (M:=N) A R S) (all : ∀ z, La_d S z)
    {Γ U : M.Domain} (hit : M.mem (j.map A) Γ) (t : Seed (M:=M) Γ (j.map R) U) :
    let D := relativeModel Z U
    let B := la_model_zf_l U Z t.transitive
    ∃ k : FullMap N D, Im_d k.map ∧ (∀ x, (k.map x).val = j.map x) ∧
      k.map R = t.real Z ∧ Seed (M:=D) (k.map A) (t.real Z) (k.map S) ∧
      ∃ e : FullMap N (relativeModel B (k.map S)), Function.Surjective e.map ∧
        (∀ x, (e.map x).val = k.map x) ∧
        ∀ σ : Sentence, N.SatisfiesSentence σ ↔ (relativeModel B (k.map S)).SatisfiesSentence σ := by
  intro D B
  have l := ZF.models_kpi_l Z
  have up : La_d U (j.map A) := la_transitive_l U l t.transitive (t.contains_left Z) hit
  let X : D.Domain := ⟨j.map A,up⟩
  obtain ⟨V,seed⟩ := seed_exists B X (t.real Z)
  have eq : V.val = j.map S := (seed.image Z B (la_inner_l Z t.transitive)).unique Z (a.image Z W im)
  have incl : La_d U (j.map S) := eq ▸ V.property
  obtain ⟨g,_,over,_⟩ := gh_kw_generated_copy Z W j im all
  have live (x : N.Domain) : La_d U (j.map x) := by
    have h := (g.map x).property
    rw [over] at h
    exact la_seed_mono_l Z t.transitive incl h
  let f : N.Domain → D.Domain := fun x => ⟨j.map x,live x⟩
  have inj : Function.Injective f := fun _ _ e => j.inj (congrArg Subtype.val e)
  have full : ∀ a y, D.mem y (f a) ↔ ∃ x, N.mem x a ∧ f x = y := by
    intro a y
    refine (j.full a y.val).trans ⟨?_,?_⟩
    · exact fun ⟨x,xa,xy⟩ => ⟨x,xa,Subtype.ext xy⟩
    · exact fun ⟨x,xa,xy⟩ => ⟨x,xa,congrArg Subtype.val xy⟩
  let k : FullMap N D := ⟨f,inj,full⟩
  have onto : Im_d k.map := by
    refine ⟨inj,full,?_⟩
    intro y oy
    let c := la_inner_l Z t.transitive
    have o := (KP.kp_ord_image_l (ZF.modelsKP B) K Subtype.val c.inj c.full).mp oy
    obtain ⟨x,xv⟩ := im.ord _ o
    exact ⟨x,Subtype.ext xv⟩
  exact ⟨k,onto,fun _ => rfl,rfl,a.image B W onto,gh_kw_generated_copy B W k onto all⟩

#print axioms gh_kw_nested_match
end UltimateL.Intro.RankMarker
