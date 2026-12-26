import UltimateL_WoodinSteelSharpTraceSeed
/-! The collapse has exactly L(C,R) as its range. This is a conclusion,
not a transitivity, class closure, or ordinal-coverage premise. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
variable {S : N.Domain} (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x, ι.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W
variable (choice : TraceChoice W κ (fun A => M.mem (ι.map A) U))
variable (v : FullMap (P) M) (vals : ∀ s : Nu_rep_m J κ,
  TraceValue (M:=M) (ι.map S) (ι.map κ) U (ι.map s.graph) (v.map (nu_pred_class_l J u s)))

set_predicate TraceBuilt / traceBuilt_m (base) in M using K := ⟪∀ z, la_sat_l(base,z)⟫

include vals rangeS choice in
theorem collapse_range_exact {w R C : N.Domain}
    (rows : ∀ A, ∃ i, N.mem i κ ∧ ∃ D, M.mem (ι.map D) U ∧ ∀ j, N.mem j D → GhRealSame (M:=N) R A i j)
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) :
    ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x, v.map x=y := by
  have zP := trace_models_zf W u choice
  let L := ZF.modelsKP zP
  obtain ⟨s,im⟩ := nu_pred_image_total_l J u W S
  have eq := collapse_fixes_seed W Z ι rangeS ultra choice v vals rows real cr seed im
  let ρ : Env N 1 := ⟨fun _ => S,fun _ => S⟩
  let τ : Env (P) 1 := ⟨fun _ => s,fun _ => s⟩
  have truth := trace_elementary W u choice (traceBuilt_m .newest) (traceBuilt_m_freeClosed _ rfl) ρ τ (fun _ => im)
  have allP : ∀ x, La_d (M:=P) s x := (traceBuilt_sat_l zP τ .newest).mp
    (truth.mpr ((traceBuilt_sat_l W ρ .newest).mpr whole))
  have st : M.TransitiveSet (ι.map S) := by
    intro a aS b ba
    obtain ⟨x,xS,rfl⟩ := (ι.full S a).mp aS
    obtain ⟨z,zx,rfl⟩ := (ι.full x b).mp ba
    exact ι.mem.mpr (seed.transitive x xS z zx)
  intro y
  constructor
  · rintro ⟨a,X,lev,yX⟩
    obtain ⟨q,qa⟩ := collapse_covers_ordinals W Z ι rangeS ultra choice v vals st lev.1
    obtain ⟨Y,hy⟩ := ja_value_exists_l s (ZF.models_kpi_l zP) q
    have up := ja_value_image_l v.map v.inj v.full hy
    have actual : Relative.Ja_value_d (M:=M) (ι.map S) a (v.map Y) := eq ▸ qa ▸ up
    have id := ja_value_unique_l _ (ZF.models_kpi_l Z) actual lev.2
    obtain ⟨p,_,px⟩ := (v.full Y y).mp (id.symm ▸ yX)
    exact ⟨p,px⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨q,Y,lev,pY⟩ := allP p
    have up := ja_value_image_l v.map v.inj v.full lev.2
    exact ⟨v.map q,v.map Y,⟨(KP.kp_ord_image_l L K v.map v.inj v.full).mp lev.1,eq ▸ up⟩,v.mem.mpr pY⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
