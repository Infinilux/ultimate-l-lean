import UltimateL_WoodinKWRelativeSentence
import UltimateL_Intro_NestedJensen

/-! A single onto copy of a generated ZF universe inside an exterior
model. Ordinal surjectivity is needed on the containing model, not an
external well-foundedness or countability of either Jensen hierarchy. -/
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
theorem gh_kw_generated_copy (j : FullMap N M) (im : Im_d j.map)
    {S : N.Domain} (all : ∀ a : N.Domain, La_d S a) :
    let H := relativeModel Z (j.map S)
    ∃ e : FullMap N H, Function.Surjective e.map ∧
      (∀ a : N.Domain, (e.map a).val = j.map a) ∧
      ∀ σ : Sentence, N.SatisfiesSentence σ ↔ H.SatisfiesSentence σ := by
  intro H
  let k := ZF.models_kpi_l W
  let l := ZF.models_kpi_l Z
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP W) K j.map j.inj j.full
  have lift (a : N.Domain) : La_d (j.map S) (j.map a) := by
    obtain ⟨b,h,⟨bo,bh⟩,ah⟩ := all a
    exact ⟨j.map b,j.map h,⟨ord.mp bo,ja_value_image_l j.map j.inj j.full bh⟩,j.mem.mpr ah⟩
  let h : N.Domain → H.Domain := fun a => ⟨j.map a,lift a⟩
  have onto : Function.Surjective h := by
    intro x
    obtain ⟨b,_,eq⟩ := relative_member l k l (FullMap.identity M) j
      (fun t ot => by
        obtain ⟨s,st⟩ := im.ord _ ot
        exact ⟨s,ord.mpr (st.symm ▸ ot),st.symm⟩) (S:=j.map S) (T:=S) rfl x.property
    exact ⟨b,Subtype.ext eq.symm⟩
  have inj : Function.Injective h := fun _ _ eq => j.inj (congrArg Subtype.val eq)
  have mem : ∀ a b, N.mem a b ↔ H.mem (h a) (h b) := fun _ _ => j.mem.symm
  have full : ∀ a y, H.mem y (h a) ↔ ∃ x, N.mem x a ∧ h x = y := by
    intro a y
    obtain ⟨b,rfl⟩ := onto y
    exact ⟨fun m => ⟨b,(mem b a).mpr m,rfl⟩,fun ⟨x,m,eq⟩ => eq ▸ (mem x a).mp m⟩
  exact ⟨⟨h,inj,full⟩,onto,fun _ => rfl,gh_kw_sentence_iso h onto mem⟩

#print axioms gh_kw_generated_copy
end UltimateL.Intro.RankMarker
