import UltimateL_WoodinGHWoodinProductOrdinalLabels

/-! H∞'s native full image really lies in ambient HOD[U,X]. First a
single ambient ordinal label defines each object. Then transitivity of
the whole image gives hereditary definability, not just OD. No arbitrary
representative, sample, dense family or enumeration is required to be
OD in the global parameter. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P w : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

theorem full_range_hod (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) {r : M.Domain}
    (oi : Ob_d r I) (ou : Ob_d r U) (of' : Ob_d r F) (x : (model Z u.1 F).Domain) :
    Hb_d r ((fullMap Z hw dc params u cc).map x) := by
  let e := fullMap Z hw dc params u cc
  let W := ZFC.models_zf_l (model_zfc Z params u)
  have od (y : (model Z u.1 F).Domain) : Ob_d r (e.map y) := by
    obtain ⟨d,ord,cert⟩ := coded_native_exists Z hw dc params u cc y
    let φ : UnarySchema 4 := ⟨closedₛ codedNative_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
    let ρ : Env M 4 := ⟨fun i => [I,U,F,d].get i,fun _ => I⟩
    apply ob_closed_l Z r φ ρ (Fin.cases oi (Fin.cases ou (Fin.cases of'
      (Fin.cases (ob_ordinal_l Z r ord) (fun i => i.elim0)))))
    intro y'
    have sat : φ.denote ρ y' ↔ CodedNative Z I U F d y' := by
      simp only [φ,schema_eval,codedNative_sat_l Z]
      rfl
    exact sat.trans ⟨fun t => coded_native_unique Z hw dc params u cc t cert,fun eq => eq.symm ▸ cert⟩
  obtain ⟨T,tr,xt,_⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP W)) W x
  refine ⟨e.map T,?_,e.mem.mpr xt,?_⟩
  · intro a ha b hb
    obtain ⟨a',at',rfl⟩ := (e.full T a).mp ha
    obtain ⟨b',ba,rfl⟩ := (e.full a' b).mp hb
    exact e.mem.mpr (tr a' at' b' ba)
  · intro a ha
    obtain ⟨a',_,rfl⟩ := (e.full T a).mp ha
    exact oa_bracket_l.mpr (od a')

set_predicate ProductDomain / productDomain_m (U I) in M :=
  ⟪∀ i, i ∈ I ↔ ∃ A ∈ U, i ∈ A⟫

set_predicate PairedRows / pairedRows_m (I b F) in M :=
  ⟪∃ P, Fn0_d(I,P,F) ∧ ∀ i p, rd_entry0_sat_l(i,p,F) ↔ i ∈ I ∧ kpair0_sat_l(p,b,i)⟫

/-- For the concrete family p_i=(b,i), neither the domain of U nor the
whole graph i↦p_i is an extra global definability hypothesis. -/
theorem paired_full_range_hod (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) {r b : M.Domain}
    (ou : Ob_d r U) (ob : Ob_d r b)
    (pairs : ∀ i p, Rd_entry_d i p F ↔ M.mem i I ∧ KPair_d M p b i)
    (x : (model Z u.1 F).Domain) : Hb_d r ((fullMap Z hw dc params u cc).map x) := by
  have domain : ProductDomain U I := fun i => ⟨fun h => ⟨I,u.1.2.1,h⟩,fun ⟨A,au,ia⟩ => u.1.1 A au i ia⟩
  have oi : Ob_d r I := by
    let φ : UnarySchema 1 := ⟨closedₛ productDomain_m (.bound 1) .newest⟩
    let ρ : Env M 1 := ⟨fun _ => U,fun _ => I⟩
    apply ob_closed_l Z r φ ρ (fun _ => ou)
    intro a
    have sat : φ.denote ρ a ↔ ProductDomain U a := by
      simp only [φ,schema_eval,productDomain_sat_l]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members _ _ (fun i => (h i).trans (domain i).symm),fun eq => eq.symm ▸ domain⟩
  have of' : Ob_d r F := by
    let φ : UnarySchema 2 := ⟨closedₛ pairedRows_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [I,b].get i,fun _ => I⟩
    apply ob_closed_l Z r φ ρ (Fin.cases oi (Fin.cases ob (fun i => i.elim0)))
    intro g
    have sat : φ.denote ρ g ↔ PairedRows I b g := by
      simp only [φ,schema_eval,pairedRows_sat_l Z.1]; rfl
    exact sat.trans ⟨fun ⟨_,gf,rd⟩ => (fn0_function_l K gf).1.1.eq_of_pairMember_iff Z.1
      (fn0_function_l K params).1.1 (fun i p => (rd i p).trans (pairs i p).symm),
      fun eq => eq.symm ▸ ⟨P,params,pairs⟩⟩
  exact full_range_hod Z hw dc params u cc oi ou of' x

#print axioms full_range_hod
#print axioms paired_full_range_hod
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
