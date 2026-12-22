import UltimateL_SteelSupercompact
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P)
    (a : FullPresentation CM order g hw rank carrier)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "B" => rt_model_l (M := N) (a.j V) a.ne
local_alias "CN" => ft_models_zfc_l CM hw rank (Ft_carrier_d.refines_l I carrier) order g
local_alias "ZN" => ZFC.models_zf_l CN

local_alias "ZD" => preserves_zf_l (ft_order_l Z carrier order) Z g

/-- Reflect every rank test. The bounded collapse is enough for the
topologies and the countable certificates, including the entire graph. -/
theorem full_rank_tests (u r b : B.Domain)
    (ub : UniversalBaire (M := D) (a.i.map u) (a.i.map r) (a.i.map b)) :
    RankUB (M := N) u.val r.val b.val (a.j V) := by
  intro X hx T ht f hf
  let x : B.Domain := ⟨X,hx⟩
  let t : B.Domain := ⟨T,ht⟩
  let l : B.Domain := ⟨f,hf⟩
  let p : FullMap B N := ⟨Subtype.val,fun _ _ e => Subtype.ext e,rank_inclusion a.trans a.ne⟩
  refine compare_test a.i (ZFC.models_zf_l a.model).1 ZD.1 p ZN.1 u r b x t l ?_ ?_ (ub _ _ _)
  · exact fun S sub => (a.onto _).mp (v_subset_mem_l _ a.height ((a.onto _).mpr ⟨t,rfl⟩) sub)
  · intro F fn
    obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct ZD (kp_pair_l (ZF.modelsKP ZD))
      (a.i.map u) (a.i.map t)
    have lowY := ZF.v_product_mem_l _ ZD a.height a.lim ((a.onto _).mpr ⟨u,rfl⟩)
      ((a.onto _).mpr ⟨t,rfl⟩) prod
    exact (a.onto F).mp (v_subset_mem_l _ a.height lowY (fun z hz => (prod z).mpr (fn.1 z hz)))

theorem full_ub_reflection (sc : SupercompactAt I δ) (u r b : B.Domain)
    (ub : UniversalBaire (M := D) (a.i.map u) (a.i.map r) (a.i.map b)) :
    UniversalBaire (M := N) u.val r.val b.val := by
  have el : Elementary a.j := full_elementary CM order g hw rank carrier a
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  have ns : SupercompactAt (pairs CN) (a.j δ) :=
    (supercompact_sat_l (pairs CN) ZN.1 (image_env_l a.j ρ) .newest).mp
      ((el _ (supercompact_m_freeClosed _ rfl) ρ).mp ((supercompact_sat_l I Z.1 ρ .newest).mpr sc))
  have lift : CaptureModel.Elementary M N a.j := by
    intro n φ cl η τ eq
    exact (Formula.closed_env_l φ cl (ρ := τ) (η := image_env_l a.j η) (funext eq)).trans
      (el φ cl η).symm
  have nr := lift.rank (ZF.modelsKP Z) (ZF.modelsKP ZN) rank
  exact ub_of_supercompact_tests CN ns nr u.property r.property b.property
    (full_rank_tests CM order g hw rank carrier a u r b ub)

/-- Full stationary tower reverse inclusion. No external well-foundedness,
countability, tree-selection hypothesis, or maximality is used. -/
theorem full_steel (sc : SupercompactAt I δ) {R Γ : M.Domain}
    (good : TopGamma (M := M) w R Γ) : FullSteel CM order g hw rank carrier a R Γ := by
  have el : Elementary a.j := full_elementary CM order g hw rank carrier a
  let ρ : Env M 3 := ⟨fun n => [w,R,Γ].get n,fun _ => w⟩
  have gn : TopGamma (M := N) (a.j w) (a.j R) (a.j Γ) :=
    (topGamma_sat_l ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((el _ (topGamma_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
        ((topGamma_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr good))
  intro u r x hu hr hx A sub ub
  obtain ⟨b,rfl,sb,_⟩ := full_subset_lift CM order g hw rank carrier a r sub
  have bn := full_ub_reflection CM order g hw rank carrier a sc u r b ub
  rw [← hu,← hr,← hx] at gn
  exact a.i.mem.mpr ((gn b.val).mpr ⟨sb,bn⟩)

#print axioms full_steel
end UltimateL.Sealing
