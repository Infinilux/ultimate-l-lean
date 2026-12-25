import UltimateL_WoodinIssue30MoveRead
/-! # A common tail gives all late cut covers, from one front embedding. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {B M N : Structure.{0}} (c : B.Models ZFC) (C : N.Models ZFC)
  (p : FullMap B M) (q : FullMap B N)
  {w Ω κ A₀ P₀ R₀ T : B.Domain}
  {f₀ f : M.Domain → Prop} {g₀ g : N.Domain → Prop} {t : B.Domain → Prop}
local_alias "z" => ZFC.models_zf_l c
local_alias "W" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP W
local_alias "E₀" => extension_l N W (q.map P₀) (q.map R₀) (q.map P₀) g₀

include p in
def AtFront (W : N.Models ZF) (P₀ R₀ : B.Domain)
    (f₀ : M.Domain → Prop) (g₀ : N.Domain → Prop) : Prop :=
  let L := extension_l N W (q.map P₀) (q.map R₀) (q.map P₀) g₀
  ∃ m : FullMap M L, Realized m f₀ ∧
    ∀ b, Gval_d N (q.map P₀) (q.map R₀) (q.map P₀) g₀ (q.map b) (m.map (p.map b))

theorem at_later {α A P R : B.Domain}
    (hw : B.IsOmega w) (ok : B.IsOrdinal κ) (ka : B.MemberSubset κ α)
    (base : Levy z w κ A₀ P₀ R₀) (low : Levy z w α A P R)
    (at₀ : AtFront p q W P₀ R₀ f₀ g₀)
    (same : ∀ u, g₀ u ↔ N.mem u (q.map P₀) ∧ g u)
    (gen : Generic_d N (q.map P) (q.map R) (q.map P) g) :
    AtFront p q W P R f₀ g := by
  have nbase := levy_image z W q hw base
  have nlow := levy_image z W q hw low
  have nw := image_omega_kp_l q.map q.inj q.full z l hw
  have no := image_ordinal_l q.map q.inj q.full z.1 (fun _ => KP.mem_minimal_exists_d l) ok
  have na := (image_subset_iff_l q.map q.inj q.full).mpr ka
  have eq : g₀ = fun u => N.mem u (q.map P₀) ∧ g u := funext fun u => propext (same u)
  subst g₀
  obtain ⟨m,r,over⟩ := at₀
  obtain ⟨_,i,keep⟩ := levy_step C nbase nlow no na nw gen
  let k : FullMap _ (extension_l N W (q.map P) (q.map R) (q.map P) g) :=
    ⟨i,keep.inj,keep.full⟩
  refine ⟨m.composed k,realized_image m k r,?_⟩
  intro b
  obtain ⟨a,t,ga,ct,val⟩ := over b
  exact ⟨a,t,ga.2,ct,keep.values _ _ val⟩

set_option maxHeartbeats 1800000 in
theorem cover_of_common_tail {K Q S : B.Domain}
    (hw : B.IsOmega w) (ord : B.IsOrdinal Ω) (kΩ : B.mem κ Ω)
    (base : Levy z w κ A₀ P₀ R₀) (high : Levy z w Ω K Q S)
    (gen : Generic_d N (q.map Q) (q.map S) (q.map Q) g)
    (at₀ : AtFront p q W P₀ R₀ f₀ g₀)
    (same : ∀ u, g₀ u ↔ N.mem u (q.map P₀) ∧ g u)
    (first : ∀ u, f₀ u → M.mem u (p.map P₀))
    (left : Split P₀ T (f₀ ∘ p.map) t (f ∘ p.map))
    (right : Split P₀ T (g₀ ∘ q.map) t (g ∘ q.map)) :
    Covers z W p q w Ω κ f g := by
  intro α A P R ha ka low
  have nlow := levy_image z W q hw low
  have nw := image_omega_kp_l q.map q.inj q.full z l hw
  have no := image_ordinal_l q.map q.inj q.full z.1 (fun _ => KP.mem_minimal_exists_d l)
    (ord.mem ha)
  have na := (image_subset_iff_l q.map q.inj q.full).mpr (ord.transitive _ ha)
  have small := (levy_step C nlow (levy_image z W q hw high) no na nw gen).1
  have contain := included c base low hw (ord.mem kΩ) ka
  have same' (u) : g₀ u ↔ N.mem u (q.map P₀) ∧ cut (q.map P) g u := by
    have sub := (image_subset_iff_l q.map q.inj q.full).mpr contain
    exact (same u).trans ⟨fun h => ⟨h.1,sub _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  obtain ⟨m,r,over⟩ := at_later c C p q hw (ord.mem kΩ) ka base low at₀ same' small
  have O := Levy.poset W nlow
  obtain ⟨i,gi⟩ := check_embedding W O small
  have agree b : m.map (p.map b) = i.map (q.map b) :=
    (over b).unique_l O W small (gi _)
  refine ⟨small,i,m,gi,agree,?_⟩
  have tailCut := (realized_pull q i (P:=P) (g':=cut (q.map P) g)
    (fun _ h => h.1)).mp (represented W O small i gi)
  rw [cut_pull] at tailCut
  have front := (realized_pull p m first).mp r
  have up := cut_replace (preserves_zf_l O W small) (q.composed i) c right left low
    (realized_congr (q.composed i) agree front) tailCut
  apply (realized_pull p m (P:=P) (fun _ h => h.1)).mpr
  rw [cut_pull]
  exact realized_congr (p.composed m) (fun b => (agree b).symm) up

#print axioms at_later
#print axioms cover_of_common_tail
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
