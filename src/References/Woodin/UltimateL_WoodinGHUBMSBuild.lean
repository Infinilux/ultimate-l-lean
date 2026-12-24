import UltimateL_WoodinGHUBMSChecks
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement

/-! # The actual numbered complement with eligible fixed heights
The usual numbered complement construction can choose its quotient height
and its ordinal alphabet at higher Woodins. Enlarging the alphabet takes
place before separating the actual tree; the projection is still exactly
the original measured failure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem two_below_woodin (proper : Wd_proper_d I) {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ∃ k, M.mem a k ∧ M.mem b k ∧ Woodin_d I k := by
  rcases KP.ordinal_trichotomy_l K oa ob with eq | lt | gt
  · obtain ⟨k,bk,wk⟩ := proper b ob
    exact ⟨k,eq.symm ▸ bk,bk,wk⟩
  · obtain ⟨k,bk,wk⟩ := proper b ob
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := (show Woodin_d I k from wk)
    exact ⟨k,reg.isCardinal.1.transitive b bk a lt,bk,wk⟩
  · obtain ⟨k,ak,wk⟩ := proper a oa
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := (show Woodin_d I k from wk)
    exact ⟨k,ak,reg.isCardinal.1.transitive a ak b gt,wk⟩

set_option maxHeartbeats 1250000 in
/-- Construct the genuine RQ Martin–Solovay complement, with the same
numbering, candidate pool and projection as the ordinary construction.
Both heights are chosen above any prescribed ground ordinal. -/
theorem gh_ub_ms_build_complement {w P U κ D τ δ Q T : M.Domain}
    (hw : M.IsOmega w) (proper : Wd_proper_d I) (od : M.IsOrdinal δ)
    (small : M.CardinalLessOrEqual I U w)
    (pow : M.IsPowerSetOf D w) (size : M.CardinalLessOrEqual I D τ)
    (oκ : M.IsOrdinal κ) (τκ : M.mem τ κ) (wκ : M.mem w κ)
    (pool : Rq_complete_pool_d w P κ U) :
    ∃ L idx θ Codes J Λ Y H S,
      Fseq_space_d I w U L ∧ M.IsSetInjectionFromTo I idx L w ∧
      M.mem δ θ ∧ M.mem θ Λ ∧ M.mem δ Λ ∧ Woodin_d I θ ∧ Woodin_d I Λ ∧
      Rq_complement_budget_d Z w P U κ θ Λ J ∧
      Rq_pool_quotients_d Z w P θ U Codes J ∧
      GhUBTreeShape Z w Λ Y H S ∧
      GhUBMSNodeDefinition w P Q T U idx θ J Λ H S ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w Y H S x ↔ ¬ Td_measured_projection_d w P Q T U x) := by
  obtain ⟨L,words,idx,ix⟩ := ZF.fseq_countable_space_l I Z hw small
  obtainₛ V,prod := ⟪U × P⟫ using I
  obtain ⟨B,bw⟩ := ZF.fseq_space_exists_l I Z hw V
  obtain ⟨β,hβ⟩ := ZFC.cardinal_rep_l I C B
  obtain ⟨g,gb⟩ := hβ.2.symm Z I
  obtain ⟨η,κη,βη,wη⟩ := two_below_woodin C proper oκ hβ.1.1
  obtain ⟨_,_,_,_,regη,_,_,_⟩ := (show Woodin_d I η from wη)
  obtain ⟨θ,δθ,ηθ,wθ⟩ := two_below_woodin C proper od regη.isCardinal.1
  obtain ⟨_,_,_,_,regθ,_,_,_⟩ := (show Woodin_d I θ from wθ)
  have cardθ := regθ.isCardinal
  have κθ := cardθ.1.transitive η ηθ κ κη
  have βθ := cardθ.1.transitive η ηθ β βη
  have no : ¬ M.CardinalLessOrEqual I θ B := fun ⟨_,f⟩ =>
    ZF.cardinal_not_le_member_l I Z cardθ βθ (ZF.exists_compositionInjection Z I f gb.1)
  have nonempty : ∃ z, M.mem z θ := ⟨κ,κθ⟩
  obtain ⟨Codes,J,chart⟩ := rq_pool_quotients_l Z C hw cardθ.1 nonempty (pool.countably_complete_l wκ)
  obtain ⟨Λ₀,oΛ₀,sub,range⟩ := rq_label_alphabet_l Z C cardθ.1 chart
  obtain ⟨Λ,θΛ,Λ₀Λ,wΛ⟩ := two_below_woodin C proper cardθ.1 oΛ₀
  obtain ⟨_,_,_,_,regΛ,_,_,_⟩ := (show Woodin_d I Λ from wΛ)
  have oΛ := regΛ.isCardinal.1
  have δΛ := oΛ.transitive θ θΛ δ δθ
  have bigger : M.MemberSubset θ Λ := oΛ.transitive.memberSubset θΛ
  have range' U a (h : Rq_label_bound_d J U a) : M.mem a Λ := oΛ.transitive Λ₀ Λ₀Λ a (range U a h)
  obtainₛ Y,pair := ⟪w × Λ⟫ using I
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨S,tree,nodes,project⟩ := rq_complement_tree_l Z hw pair space
    (P:=P) (Q:=Q) (T:=T) (U_t:=U) (e:=idx) (θ:=θ) (J:=J)
  exact ⟨L,idx,θ,Codes,J,Λ,Y,H,S,words,ix,δθ,θΛ,δΛ,wθ,wΛ,
    ⟨cardθ,κθ,⟨V,B,β,prod,bw,βθ,g,gb.1⟩,bigger,range'⟩,
    chart,⟨oΛ,pair,space,tree⟩,nodes,
    fun x fx => (project x fx).trans
      (rq_checks_exact_l Z C hw small pow size oκ τκ wκ pool prod bw cardθ.1 no chart words ix
        (oΛ.transitive θ θΛ κ κθ) range')⟩

#print axioms gh_ub_ms_build_complement
end UltimateL.Intro.RankMarker
