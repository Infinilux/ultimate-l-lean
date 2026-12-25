import UltimateL_WoodinKWAbsorb

/-! Pointwise bounded collapse capture in the *same* exterior and
over the *same* HOD. The cut may be prescribed arbitrarily high below
the old ω₁. Different points may still use different generics here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 910000
open LargeCardinal Pmax


def GhKWCollapseBirth {N : Structure.{0}} (C : N.Models ZFC) (e : FullMap N M)
    (γ x : M.Domain) : Prop :=
  let W := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP W)
  ∀ a, M.mem (e.map a) γ → ∃ v κ D O,
    N.IsOmega v ∧ N.IsUncountableCardinal I v κ ∧ N.mem a κ ∧ M.mem (e.map κ) γ ∧
    Fseq_space_d I v κ D ∧ Cond_order_d N D O D ∧
    (∀ q r, Entry_d N q r O ↔ N.mem q D ∧ N.mem r D ∧ N.MemberSubset r q) ∧
    ∃ G, Generic_d N D O D G ∧ ∃ k : FullMap (extension_l N W D O D G) M,
      (∀ a y, Gval_d N D O D G a y → k.map y = e.map a) ∧ ∃ t, k.map t = x

theorem gh_kw_collapse_birth {w p T γ x : M.Domain}
    (small : GhKWSmallPowers Z w γ) (od : Ob_d p T) (alg : GhKWPointAlgebra Z w p T γ)
    (xt : M.mem x T) (xf : M.IsSetFunctionFromTo J x w w) :
    GhKWCollapseBirth (hb_model_zfc_l Z p) (ghKWHODMap Z p) γ x := by
  obtain ⟨S,space,B,O,z,L,C,l₀,Ω,chart,cba,cf,card,same,lt,_⟩ := alg
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  let e := ghKWHODMap Z p
  let CN := hb_model_zfc_l Z p
  have hw := small.nat
  have hs := gh_wide_fseq_hod Z hw space p
  obtain ⟨F,filter,g,_⟩ := gh_woodin_local_bare_extension Z hw space hs od chart xt xf
  obtain ⟨Q,T',b,pos,ord,gen,bg,top⟩ := gh_kw_positive W cba g
  have sub : M.MemberSubset F (e.map Q) := by
    intro q qF
    obtain ⟨a,_,rfl⟩ := (e.full B q).mp ((filter q).mp qF).1
    exact e.mem.mpr (gen.proper a qF).1
  intro a low
  obtain ⟨u,uw⟩ := ZF.exists_omega W
  have lowLam : M.mem (e.map l₀) γ := same ▸ (show M.mem l₀.val Ω.val from lt)
  obtain ⟨κ,ck,ak,lk,klt⟩ := gh_kw_power_step Z CN e small uw low lowLam
  obtain ⟨D,U,sp,order,rd⟩ := fseq_collapse_order_l W uw κ
  have size : N.CardinalLessOrEqual I Q κ := by
    obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection W I (show N.MemberSubset Q B from fun q h => ((pos q).mp h).1)
    obtain ⟨f,fi⟩ := card.2.symm W I
    obtain ⟨_,qLam⟩ := ZF.exists_compositionInjection W I hi fi.1
    obtain ⟨_,lκ⟩ := ZF.exists_inclusionInjection W I (ck.1.1.transitive l₀ lk)
    exact ZF.exists_compositionInjection W I qLam lκ
  obtain ⟨G,gg,k,fix,H,he⟩ := gh_kw_absorb Z CN e small ord sub gen bg top uw ck size klt sp order rd
  let E := extension_l N W D U D G
  have we := preserves_zf_l order W gg
  obtain ⟨q,qg⟩ := gg.inhabited
  obtain ⟨i,ic,_,_⟩ := check_map_l order W gg qg
  have ground (c : N.Domain) : k.map (i c) = c.val := fix c (i c)
    ((gval_check_map_l order W gg qg i ic c (i c)).mpr rfl)
  have onto v (ov : M.IsOrdinal v) : ∃ d, k.map d=v :=
    ⟨i ⟨v,ha_ordinal_l Z false p ov⟩,ground _⟩
  obtain ⟨v,vo⟩ := ZF.exists_omega we
  have ew := (image_omega_kp_l k.map k.inj k.full we K vo).eq_l Z.1 hw
  let A : N.Domain := ⟨S,hs⟩
  have read := @gh_woodin_local_point_iff_filter M Z E we k onto v (i A) (i B) (i L) (i C)
    p T x F vo
  have sa : k.map (i A) = S := ground A
  rw [ew,sa,ground B,ground L,ground C] at read
  exact ⟨u,κ,D,U,uw,ck,ak,klt,sp,order,rd,G,gg,k,fix,
    (read space chart.1 chart.2.1 cf chart.2.2.2.2.2 xt xf filter).mpr ⟨H,he⟩⟩

#print axioms gh_kw_collapse_birth
end UltimateL.Intro.RankMarker
