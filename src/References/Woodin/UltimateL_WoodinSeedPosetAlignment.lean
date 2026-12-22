import UltimateL_CaptureFixed
import UltimateL_LevyCollapse
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

/-! # Same forcing below the seed's critical rank

An abstract Lévy order may include irrelevant non-pair members. Trim
the order to its actual edges on the condition carrier, so it has
bounded rank without changing any generic or checked evaluation.
On the cleaned presentation the collapsed seed map and the elementary
lift use literally the same order and generic filter. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ZN" => ZFC.models_zf_l CN

/-- Normalize the order as an actual bounded relation, preserving the
source forcing quotient and every checked ground value up to its
canonical order-congruence isomorphism. -/
theorem clean_levy_order_in_rank
    {δ V ω α K P U : M.Domain} (rank : V_d I δ V) (lim : M.IsLimitOrdinal δ)
    (low : Levy Z ω α K P U) (bound : M.mem P V)
    {H : M.Domain → Prop} (gen : Generic_d M P U P H) :
    ∃ R, M.mem R V ∧ Levy Z ω α K P R ∧ Generic_d M P R P H ∧
      Miso_over_d (extension_l M Z P U P H) (extension_l M Z P R P H)
        (Gval_d M P U P H) (Gval_d M P R P H) := by
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I P P
  obtainₛ R,read := ⟪r ∈ Q | ∃ a ∈ P, ∃ b ∈ P, kpair_sat_l(r,a,b) ∧ entry_sat_l(a,b,U)⟫
  have eq a b : Entry_d M a b R ↔ Entry_d M a b U := by
    constructor
    · rintro ⟨r,ab,hr⟩
      obtain ⟨_,x,_,y,_,xy,out⟩ := (read r).mp hr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab xy
      exact out
    · intro ab
      obtain ⟨r,rd⟩ := I.total a b
      obtain ⟨ha,hb,_⟩ := (low.order a b).mp ab
      exact ⟨r,rd,(read r).mpr ⟨(prod r).mpr ⟨a,ha,b,hb,rd⟩,a,ha,b,hb,rd,ab⟩⟩
  refine ⟨R,v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim bound bound prod)
    (fun r hr => ((read r).mp hr).1),
    ⟨low.positions,low.conditions,fun a b => (eq a b).trans (low.order a b)⟩,?_,?_⟩
  · exact (generic_order_l (fun a b _ _ => (eq a b).symm) H).mp gen
  · exact extension_order_congr_l Z (fun a b _ _ => (eq a b).symm)

/-- On a forcing presentation in Vδ, the two maps identify actual
objects P and U and the entire pushed filter, not just compatibility
of its finite pieces. Neither map is identified above Vδ. -/
theorem seed_cut_bounded_forcing_alignment
    {δ T V P U : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (cut : CutCopy M N T j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
    (pV : M.mem P V) (uV : M.mem U V)
    {H : M.Domain → Prop} (contained : ∀ p, H p → M.mem p P) :
    c P = j P ∧ c U = j U ∧ Em_generic_d c H = Em_generic_d j H := by
  refine ⟨cut.fixed seed sc rank vt pV,cut.fixed seed sc rank vt uV,funext fun q => propext ?_⟩
  have agree p (hp : H p) := cut.fixed seed sc rank vt (v_transitive_l I rank P pV p (contained p hp))
  exact ⟨fun ⟨p,hp,eq⟩ => ⟨p,hp,(agree p hp).symm.trans eq⟩,
    fun ⟨p,hp,eq⟩ => ⟨p,hp,(agree p hp).trans eq⟩⟩

#print axioms clean_levy_order_in_rank
#print axioms seed_cut_bounded_forcing_alignment

end UltimateL.Intro.WeakCollapse
