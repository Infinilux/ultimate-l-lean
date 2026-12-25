import UltimateL_WoodinIssue30TwinExtension
/-!
# One package and one pullback for every specified parameter

The embedding π need not be onto, and is not assumed to send a
transitive closure onto its image. A true ordered pair, its two
projections, and fixed finite iteration suffice.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {W N : Structure.{0}} (D : W.Models ZFC) (E : N.Models ZFC)
local_alias "zW" => ZFC.models_zf_l D
local_alias "zN" => ZFC.models_zf_l E
variable {μ : M.Domain → N.Domain} {π : W.Domain → N.Domain}
    (diag : Elementary μ) (ground : Elementary π)

section
variable {V : Structure.{0}} (e : Extensional V)
set_predicate PairExists / pairExists_m (p) in V using e :=
  ⟪∃ a b, kpair0_sat_l(p,a,b)⟫
end

def Aligned (μ : M.Domain → N.Domain) (π : W.Domain → N.Domain) (p : M.Domain) :=
  ∃ x, π x = μ p

include C E diag in
theorem element_pair {p a b : M.Domain} (h : KPair_d M p a b) :
    KPair_d N (μ p) (μ a) (μ b) := by
  let ρ : Env M 3 := ⟨fun i => [p,a,b].get i,fun _ => p⟩
  apply (kpair0_sat_l zN.1 (image_env_l μ ρ) (.bound 0) (.bound 1) (.bound 2)).mp
  exact (diag _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
    ((kpair0_sat_l Z.1 ρ _ _ _).mpr h)

include C D E diag ground in
theorem unpair {p a b : M.Domain} (h : KPair_d M p a b)
    (hit : Aligned μ π p) : Aligned μ π a ∧ Aligned μ π b := by
  obtain ⟨x,eq⟩ := hit
  have pair := element_pair C E diag h
  let ρ : Env W 1 := ⟨fun _ => x,fun _ => x⟩
  have ex : PairExists (V:=W) x := by
    apply (pairExists_sat_l zW.1 ρ .newest).mp
    apply (ground _ (pairExists_m_freeClosed _ rfl) ρ).mpr
    apply (pairExists_sat_l zN.1 (image_env_l π ρ) .newest).mpr
    refine ⟨μ a,μ b,?_⟩
    change KPair_d N (π x) (μ a) (μ b)
    rwa [eq]
  obtain ⟨l,r,lr⟩ := ex
  have eqp := element_pair D E ground lr
  rw [eq] at eqp
  have both := kpair_injective_l N eqp pair
  exact ⟨⟨l,both.1⟩,⟨r,both.2⟩⟩

include C in
theorem pack_list (xs : List M.Domain) :
    ∃ p, ∀ {W N : Structure.{0}}, W.Models ZFC → N.Models ZFC →
      ∀ {μ : M.Domain → N.Domain} {π : W.Domain → N.Domain}, Elementary μ → Elementary π →
      Aligned μ π p → ∀ x ∈ xs, Aligned μ π x := by
  induction xs with
  | nil =>
    obtain ⟨a,_⟩ := KP.exists_empty k
    exact ⟨a,by simp⟩
  | cons a l ih =>
    obtain ⟨b,prev⟩ := ih
    obtain ⟨p,pair⟩ := I.total a b
    refine ⟨p,?_⟩
    intro W N D E μ π em ep hit x hx
    obtain ⟨ha,hb⟩ := unpair C D E em ep pair hit
    rcases List.mem_cons.mp hx with rfl|xl
    · exact ha
    · exact prev D E em ep hb x xl

theorem aligned_ground (C : M.Models ZFC) (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ) (cof : Unbounded C Λ)
    (ψ : Rt_form_m 4) (xs : List M.Domain) :
    ∃ pack, ∃ F : TwinGround M w Λ pack, ∀ x ∈ xs, Aligned F.μ F.π x := by
  obtain ⟨p,h⟩ := pack_list C xs
  obtain ⟨F⟩ := twin_ground C hw lim wl cof ψ p
  exact ⟨p,F,h F.cw F.cn F.diag F.ground ⟨F.x,F.packed⟩⟩

#print axioms aligned_ground
end UltimateL.Intro.WeakCollapse.Steel66
