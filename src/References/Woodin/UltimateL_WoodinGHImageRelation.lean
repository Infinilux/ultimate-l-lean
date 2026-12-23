import UltimateL_WoodinGHCodedPresentation
import UltimateL_WoodinGHCodingChoices
import UltimateL_WoodinHCPackedAnchor
import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! Bounded relations in the range of a membership-full KP embedding. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open Pmax
variable {L : Structure.{0}} (k : L.Models KP) (e : FullMap L M)

include Z k in
theorem gh_image_relation {n} (φ : Delta0BinarySchema n) (ρ : Env L n) (A B : L.Domain) :
    ∃ U : L.Domain, ∀ x y, Rd_entry_d x y (e.map U) ↔
      M.mem x (e.map A) ∧ M.mem y (e.map B) ∧
      φ.toBinarySchema.denote (image_env_l e.map ρ) x y := by
  obtain ⟨P,p⟩ := KP.exists_pair k A B
  obtain ⟨X,h⟩ := KP.exists_union k P
  obtain ⟨S,s⟩ := rw_rel_exists_l k φ ρ X
  obtain ⟨D,d⟩ := KP.kprod_exists_l k A B
  obtainₛ U,u := ⟪q ∈ D | q ∈ S⟫ via₀ k
  have bd q (qu : L.mem q U) : ∃ a b, KPair_d L q a b := by
    obtain ⟨a,_,b,_,ab⟩ := (d q).mp ((u q).mp qu).1
    exact ⟨a,b,ab⟩
  have img a b : φ.toBinarySchema.denote ρ a b ↔
      φ.toBinarySchema.denote (image_env_l e.map ρ) (e.map a) (e.map b) := by
    have t := delta0_image_l e.map e.inj e.full φ.delta0 ((ρ.push a).push b)
    rw [image_env_push_l,image_env_push_l] at t
    rw [BinarySchema.denote_iff,BinarySchema.denote_iff]
    exact t
  refine ⟨U,fun x y => ?_⟩
  constructor
  · intro xy
    obtain ⟨a,b,⟨q,ab,qu⟩,rfl,rfl⟩ := (image_entries_l e.map e.full bd x y).mp xy
    obtain ⟨qd,qs⟩ := (u q).mp qu
    obtain ⟨a',ha,b',hb,ab'⟩ := (d q).mp qd
    obtain ⟨rfl,rfl⟩ := kpair_injective_l L ab ab'
    exact ⟨e.mem.mpr ha,e.mem.mpr hb,(img a b).mp
      ((s.entry_l k).mp ⟨q,ab,qs⟩).2.2⟩
  · rintro ⟨xa,yb,v⟩
    obtain ⟨a,ha,rfl⟩ := (e.full A x).mp xa
    obtain ⟨b,hb,rfl⟩ := (e.full B y).mp yb
    have ax : L.mem a X := (h a).mpr ⟨A,(p A).mpr (.inl rfl),ha⟩
    have bx : L.mem b X := (h b).mpr ⟨B,(p B).mpr (.inr rfl),hb⟩
    obtain ⟨q,ab,qs⟩ := (s.entry_l k).mpr ⟨ax,bx,(img a b).mpr v⟩
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 a b U).mp
      ⟨q,ab,(u q).mpr ⟨(d q).mpr ⟨a,ha,b,hb,ab⟩,qs⟩⟩

#print axioms gh_image_relation
end UltimateL.Intro.RankMarker
