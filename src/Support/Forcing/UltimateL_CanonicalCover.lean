import UltimateL_SingleGraph
import UltimateL_CaptureCanonical
import UltimateL_CollapseRank
import UltimateL_QuotientRegular

/-!
# Lemmas 2.12–2.14, without assumed hulls or Skolem codes

The graph of the old partial function is constructed from the
single-parameter defining formula. The well-order used to choose the
canonical Skolem graph is a restriction of the parameter well-order.
Both sizes of the side conditions are handled.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {X x P R : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem canonical_graphs (std : Omega_std_d a.omega) (data : a.Data I) :
    ∃ D T G, SkolemGraph I a.omega a.high D T G a.relation ∧
      ∀ X, a.HighCond I X → GraphCodes I a.omega a.high a.smallPower X a.delta T G a.relation := by
  obtain ⟨D,T,G,sk,closed⟩ := canonical_high C (std_of_numerals (Z).1 std) data
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  refine ⟨D,T,G,sk,?_⟩
  intro X hx s Y H ss sg seed z hz low
  have tr := v_transitive_l I data.highRank
  have ex := hx.1.agree p.agrees
  have sx := hx.2.1 a.smallPower (by simp [Parameters.highNames])
  have sa := tr _ (ex.1 _ sx) _ ss
  have ya : Sub M Y a.high := fun y hy => ((sg y).mp hy).symm ▸ sa
  obtain ⟨U,L,un,d,xl,yl,el⟩ := dcl_hull C data.towerData.omega std data.above
    data.regular.isCardinal data.highRank p.limit p.coded p.well
    (show XCond I a.kind a.omega a.delta (fun x y => Rd_entry_d x y W) a.high a.highNames X from
      ⟨ex,hx.2⟩) (singleton_small Z data.towerData.omega data.above data.regular.isCardinal sg) ya
  have orig : Elem M a.relation a.high L :=
    el.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm)
  have zl := seed.2.2.2.2 L xl yl (closed L orig) z hz
  obtain ⟨β,_,bd,V,rv,zv⟩ := low
  have dt := data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _ (data.toRankData.delta_low Z)
  have bt := data.thetaRegular.isCardinal.1.transitive _ dt _ bd
  have zt := v_transitive_l I data.middleRank _ (ZF.v_mem_l I Z rv data.middleRank bt) _ zv
  obtain ⟨f,df,fn,edge⟩ := singleton_graph Z data.highRank p.limit ex sx (theta_mem C data hx)
    ss zt un sg ((d z).mp zl)
  exact ⟨f,paramDcl hx.1.1 (mem_of_definable ex df),fn,edge⟩

theorem lemma_2_12_native (std : Omega_std_d a.omega) (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (xθ : M.mem x a.thetaRank) (hx : a.HighCond I X) :
    ∃ H, a.HighCond I H ∧ EndExt M a.delta (V_d I) H X ∧ Covers M a.smallPower x H := by
  obtain ⟨_,_,_,sk,codes⟩ := canonical_graphs C std data
  exact lemma_2_12 C data strong sk codes xθ hx

theorem corollary_2_13_native (std : Omega_std_d a.omega) (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) (gen : Generic_d M P R P K) :
    ∀ α, M.mem α a.delta →
      ∃ d, unionK M K d ∧ M.mem d a.thetaRank ∧ M.mem d a.delta ∧ M.mem α d := by
  obtain ⟨_,_,_,sk,codes⟩ := canonical_graphs C std data
  exact corollary_2_13 C data strong sk codes side gen

/-- The two height identifications and the actual relative low
cumulative hierarchy, all in the same generic extension. -/
theorem lemma_2_14_native (std : Omega_std_d a.omega) (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) (gen : Generic_d M P R P K) :
    ∃ (e : M.Domain → (E).Domain) (U Y B π σ d : (E).Domain) (ω₁ : M.Domain),
      (∀ x, Gval_d M P R P K x (e x)) ∧
      CollapsedSide (N := E) a K e U Y B π σ d ∧
      M.IsCardinalSuccessor I ω₁ a.omega ∧
      (E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.cond_order C) Z gen)))
        (e ω₁) (e a.omega) ∧
      (a.kind = .countable → d = e ω₁) ∧
      (a.kind = .full → d = e a.delta) ∧
      ∃ W b, (E).mem W B ∧ Rd_entry_d (e a.low) W π ∧
        Rd_entry_d (e a.lowHeight) b π ∧ Vr_d B b W := by
  obtain ⟨_,_,_,sk,codes⟩ := canonical_graphs C std data
  obtain ⟨e,U,Y,B,π,σ,d,ω₁,old,h,h₁,h₂,count,full⟩ :=
    lemma_2_14_heights C data strong sk codes side gen
  exact ⟨e,U,Y,B,π,σ,d,ω₁,old,h,h₁,h₂,count,full,
    h.lemma_2_14_rank Z (preserves_zf_l (side.cond_order C) Z gen) data.toRankData⟩

end UltimateL.CoveringInternal
