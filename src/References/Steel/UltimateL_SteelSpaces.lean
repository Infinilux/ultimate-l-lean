import UltimateL_SteelBoth
import UltimateL_WoodinThetaCut
import UltimateL_CaptureRanks
import UltimateL_CaptureProducts

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v t

/-! Compare the same topological test in two ambient models. The
common transitive part need not satisfy any collection scheme. -/
section
variable {K : Structure.{t}} {D : Structure.{v}} (e : FullMap K D)
variable (a : Extensional K) (b : Extensional D)
local_alias "i" => e.map

theorem image_opens (X T : K.Domain) :
    OpenFamily (M := K) X T ↔ OpenFamily (M := D) (i X) (i T) := by
  let ρ : Env K 2 := ⟨fun n => [X,T].get n,fun _ => X⟩
  exact (openFamily_sat_l ρ (.bound 0) (.bound 1)).symm.trans
    ((delta0_image_l i e.inj e.full (openFamily_delta ..) ρ).trans
      (openFamily_sat_l (image_env_l i ρ) (.bound 0) (.bound 1)))

theorem image_union_at (X T S : K.Domain) :
    UnionAt (M := K) X T S ↔ UnionAt (M := D) (i X) (i T) (i S) := by
  let ρ : Env K 3 := ⟨fun n => [X,T,S].get n,fun _ => X⟩
  exact (unionAt_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l i e.inj e.full (unionAt_delta ..) ρ).trans
      (unionAt_sat_l (image_env_l i ρ) (.bound 0) (.bound 1) (.bound 2)))

include a b in
theorem image_continuous (w R X T f : K.Domain) :
    Continuous (M := K) w R X T f ↔ Continuous (M := D) (i w) (i R) (i X) (i T) (i f) := by
  let ρ : Env K 5 := ⟨fun n => [w,R,X,T,f].get n,fun _ => w⟩
  exact (continuous_sat_l a ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l i e.inj e.full (continuous_delta ..) ρ).trans
      (continuous_sat_l b (image_env_l i ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

include a b in
theorem image_certificate (w R A X T f F : K.Domain) :
    BaireCertificate (M := K) w R A X T f F ↔
    BaireCertificate (M := D) (i w) (i R) (i A) (i X) (i T) (i f) (i F) := by
  let ρ : Env K 7 := ⟨fun n => [w,R,A,X,T,f,F].get n,fun _ => w⟩
  exact (baireCertificate_sat_l a ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l i e.inj e.full (baireCertificate_delta ..) ρ).trans
      (baireCertificate_sat_l b (image_env_l i ρ) (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

variable {M : Structure.{u}} (p : FullMap K M) (m : Extensional M)
local_alias "j" => p.map

include a b m in
theorem compare_test (w R A X T f : K.Domain)
    (sub : ∀ S, D.MemberSubset S (i T) → ∃ s, i s = S)
    (graphs : ∀ F, Fn0_d (M := D) (i w) (i T) F → ∃ g, i g = F)
    (ub : Topology (M := D) (i X) (i T) →
      Continuous (M := D) (i w) (i R) (i X) (i T) (i f) →
      ∃ F, BaireCertificate (M := D) (i w) (i R) (i A) (i X) (i T) (i f) F)
    (top : Topology (M := M) (j X) (j T))
    (cont : Continuous (M := M) (j w) (j R) (j X) (j T) (j f)) :
    ∃ F, BaireCertificate (M := M) (j w) (j R) (j A) (j X) (j T) (j f) F := by
  have h : Topology (M := D) (i X) (i T) := by
    refine ⟨(image_opens e X T).mp ((image_opens p X T).mpr top.1),?_⟩
    intro S hs
    obtain ⟨s,rfl⟩ := sub S hs
    exact (image_union_at e X T s).mp ((image_union_at p X T s).mpr (top.2 (j s))) hs
  obtain ⟨F,hF⟩ := ub h ((image_continuous e a b w R X T f).mp
    ((image_continuous p a m w R X T f).mpr cont))
  obtain ⟨g,rfl⟩ := graphs _ hF.1.1
  exact ⟨j g,(image_certificate p a m w R A X T f g).mp
    ((image_certificate e a b w R A X T f g).mpr hF)⟩
end

section
variable {M : Structure.{u}}
set_predicate RankUB / rankUB_m (w R A V) in M :=
  ⟪∀ X ∈ V, ∀ T ∈ V, ∀ f ∈ V, topology_sat_l(X,T) → continuous_sat_l(w,R,X,T,f) →
    ∃ F, baireCertificate_sat_l(w,R,A,X,T,f,F)⟫

theorem rankUB_elementary {N : Structure.{v}} (a : Extensional M) (b : Extensional N)
    {j : M.Domain → N.Domain} (el : Elementary j) {w R A V : M.Domain}
    (h : RankUB (M := M) w R A V) : RankUB (M := N) (j w) (j R) (j A) (j V) := by
  let ρ : Env M 4 := ⟨fun n => [w,R,A,V].get n,fun _ => w⟩
  have sat := (rankUB_sat_l a ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr h
  exact (rankUB_sat_l b (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((el _ (rankUB_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).mp sat)
end
#print axioms compare_test
end UltimateL.Sealing
