import UltimateL_RelativeTrace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! Goldberg--Hathaway, Lemma 9.2, uses a coded transitive model of
ZF minus Power Set to present an ordinal-definable homogeneous
system. The relevant power-set accuracy is what makes its measures
genuine measures. Here the source uses only KP and its actual named
power set on the particular carrier, not a global Power Set axiom. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
open UltimateL.Sealing

universe u v
variable {K : Structure.{u}} {M : Structure.{v}}
variable (k : K.Models KP) (Z : M.Models ZF) (e : FullMap K M)
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include k Z in
/-- A covered ordinal coordinate set captures all subsets of an actual
coded carrier injected into it. Only bounded separation is used in
the coded model. -/
theorem gh_coded_subsets_of_injection {D η f : K.Domain}
    (fF : K.IsSetInjectionFromTo I f D η)
    (subsets : ∀ A, M.MemberSubset A (e.map η) → ∃ a : K.Domain, e.map a = A) :
    ∀ A, M.MemberSubset A (e.map D) → ∃ a : K.Domain, e.map a = A := by
  intro A ad
  let g := e.map f
  have image := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  obtainₛ B, b := ⟪i ∈ (e.map η) | ∃ x ∈ A, rd_entry0_sat_l(x,i,g)⟫ using J
  obtain ⟨s,eq⟩ := subsets B (fun i hi => ((b i).mp hi).1)
  obtainₛ a, law := ⟪x ∈ D | ∃ i ∈ s, rd_entry0_sat_l(x,i,f)⟫ via₀ k
  refine ⟨a,Z.1.eq_of_same_members _ _ (fun y => ⟨?_,?_⟩)⟩
  · intro ay
    obtain ⟨x,xa,rfl⟩ := (e.full a y).mp ay
    obtain ⟨_,i,si,xi⟩ := (law x).mp xa
    obtain ⟨_,v,vA,vi⟩ := (b (e.map i)).mp (eq ▸ e.mem.mpr si)
    obtain ⟨z,_,rfl⟩ := (e.full D v).mp (ad v vA)
    exact fF.2 x z i xi ((image z i f).mpr vi) ▸ vA
  · intro yA
    obtain ⟨x,xd,rfl⟩ := (e.full D y).mp (ad y yA)
    obtain ⟨i,hi,xi⟩ := fF.1.2.2 x xd
    have ei := (b (e.map i)).mpr ⟨e.mem.mpr hi,e.map x,yA,(image x i f).mp xi⟩
    exact e.mem.mpr ((law x).mpr ⟨xd,i,e.mem.mp (eq ▸ ei),xi⟩)

include k Z in
/-- The ultrafilter in the collapsed witness is the very same ambient
ultrafilter once actual subsets of its carrier are covered. The
source need not model ZF, and the original measure is not replaced
by an ambient ultrafilter chosen by an extension theorem. -/
theorem gh_ambient_ultrafilter_of_coded_subsets {D U P : K.Domain}
    (power : K.IsPowerSetOf P D) (ultra : Maximal_d (ℳ := K) D U)
    (subsets : ∀ A, M.MemberSubset A (e.map D) → ∃ a : K.Domain, e.map a = A) :
    Maximal_d (ℳ := M) (e.map D) (e.map U) := by
  have sub {A B : K.Domain} :=
    image_subset_iff_l e.map e.inj e.full (a := A) (b := B)
  apply maximal_of_decides_d (ZF.modelsKP Z)
  · refine ⟨?_,e.mem.mpr ultra.1.2.1,?_,?_⟩
    · intro A aU
      obtain ⟨a,au,rfl⟩ := (e.full U A).mp aU
      exact sub.mpr (ultra.1.1 a au)
    · intro A B aU ab bd
      obtain ⟨a,au,rfl⟩ := (e.full U A).mp aU
      obtain ⟨b,rfl⟩ := subsets B bd
      exact e.mem.mpr (ultra.1.2.2.1 a b au (sub.mp ab) (sub.mp bd))
    · intro A B aU bU
      obtain ⟨a,au,rfl⟩ := (e.full U A).mp aU
      obtain ⟨b,bu,rfl⟩ := (e.full U B).mp bU
      obtain ⟨c,cu,ca,cb⟩ := ultra.1.2.2.2 a b au bu
      exact ⟨e.map c,e.mem.mpr cu,sub.mpr ca,sub.mpr cb⟩
  · intro A AU
    obtain ⟨a,au,rfl⟩ := (e.full U A).mp AU
    obtain ⟨x,xa⟩ := ultra.2.1 a au
    exact ⟨e.map x,e.mem.mpr xa⟩
  · intro A B ad comp
    obtain ⟨a,rfl⟩ := subsets A ad
    obtain ⟨b,rfl⟩ := subsets B (fun x hx => ((comp x).mp hx).1)
    have test x : K.mem x b ↔ K.mem x D ∧ ¬ K.mem x a :=
      e.mem.symm.trans ((comp (e.map x)).trans (and_congr e.mem (not_congr e.mem)))
    exact (maximal_decides_d k power ultra (sub.mp ad) test).imp e.mem.mpr e.mem.mpr

include k Z in
/-- Source-exact form of the GH coding use: agreement on subsets of
one bounding ordinal is enough to recognize the actual coded row. -/
theorem gh_ambient_ultrafilter_of_coded_ordinal_power {D U P η f : K.Domain}
    (power : K.IsPowerSetOf P D) (ultra : Maximal_d (ℳ := K) D U)
    (fF : K.IsSetInjectionFromTo I f D η)
    (subsets : ∀ A, M.MemberSubset A (e.map η) → ∃ a : K.Domain, e.map a = A) :
    Maximal_d (ℳ := M) (e.map D) (e.map U) :=
  gh_ambient_ultrafilter_of_coded_subsets k Z e power ultra
    (gh_coded_subsets_of_injection k Z e fF subsets)

#print axioms gh_coded_subsets_of_injection
#print axioms gh_ambient_ultrafilter_of_coded_subsets
#print axioms gh_ambient_ultrafilter_of_coded_ordinal_power
end UltimateL.Intro.RankMarker
