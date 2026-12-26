import UltimateL_WoodinGHWoodinProductCompare
import UltimateL_WoodinGHWoodinProductReal
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters

/-! # Adjoining an actual real to all local parameter lists

The enriched family is collected in the original ZF model, and is
σ ↦ HOD[pσ,x]. Old sections have exactly the same native values, while
this family also has a genuine section whose native value is x. No
enrichment or diagonal representative of an arbitrary real in the old
ground is postulated. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)

set_predicate Augment / augment_m (F x i q) in M := ⟪∃ p, rd_entry0_sat_l(i,p,F) ∧ kpair0_sat_l(q,p,x)⟫

structure Enrichment (I F x Q : M.Domain) : Prop where
  rows : ∀ i q, Rd_entry_d i q Q ↔ M.mem i I ∧ Augment F x i q

include Z params in
theorem enrichment_exists (x : M.Domain) : ∃ A Q, Fn0_d I A Q ∧ Enrichment I F x Q := by
  have total i (hi : M.mem i I) : ∃ q, Augment F x i q := by
    obtain ⟨p,_,ip⟩ := params.2.1 i hi
    obtain ⟨q,k⟩ := J.total p x
    exact ⟨q,p,ip,k⟩
  have unique i (_hi : M.mem i I) q r (hq : Augment F x i q) (hr : Augment F x i r) : q=r := by
    obtain ⟨a,ia,aq⟩ := hq
    obtain ⟨b,ib,br⟩ := hr
    exact J.unique aq (((fn0_function_l K params).1.2 i a b ia ib).symm ▸ br)
  obtainₛ (via [unique]) A,range := ⟪i ∈ I ↦ q | Augment(F,x,i,q)⟫ using J
  obtainₛ (point) Q,fn,read := ⟪i ∈ I ↦ q ∈ A | Augment(F,x,i,q)⟫ using J
  case bound => exact fun i q h a => (range q).mpr ⟨i,h,a⟩
  exact ⟨A,Q,fn0_of_function_l K fn,⟨read⟩⟩

include Z in
private theorem change_hod {p q y : M.Domain} (pq : Ob_d q p) (v : Hb_d p y) : Hb_d q y := by
  obtain ⟨T,tt,yt,all⟩ := v
  exact ⟨T,tt,yt,fun a at' => oa_bracket_l.mpr (ob_trans_l Z pq (oa_bracket_l.mp (all a at')))⟩

noncomputable def promote {x Q : M.Domain} (en : Enrichment I F x Q) (f : Section I F) : Section I Q where
  bound := f.bound
  graph := f.graph
  fn := f.fn
  hod := fun i q y iq iy => by
    obtain ⟨_,p,ip,pq⟩ := (en.rows i q).mp iq
    exact change_hod Z (ob_pair_components_l Z q (ob_parameter_l Z q) pq).1 (f.hod i p y ip iy)

theorem promote_same {x A Q : M.Domain} (qpar : Fn0_d I A Q) (en : Enrichment I F x Q) (f : Section I F) :
    (fullMap Z hw dc qpar u cc).map (germ u.1 (promote Z en f)) =
      (fullMap Z hw dc params u cc).map (germ u.1 f) := by
  apply native_compare Z u.1 (collapse_spec Z hw dc qpar u cc _) (collapse_spec Z hw dc params u cc f)
  exact (raw_eq Z u.1 f f).mpr ⟨I,u.1.2.1,fun _ _ => rfl⟩

theorem enriched_real {x A Q : M.Domain} (qpar : Fn0_d I A Q) (en : Enrichment I F x Q) (fx : Fn0_d w w x) :
    ∃ r : Section I Q, (∀ i : Index I, val r i=x) ∧
      (fullMap Z hw dc qpar u cc).map (germ u.1 r)=x := by
  have real i q (iq : Rd_entry_d i q Q) : Hb_d q x := by
    obtain ⟨_,p,_,pq⟩ := (en.rows i q).mp iq
    apply ha_of_members_l Z (oa_bracket_l.mpr (ob_pair_components_l Z q (ob_parameter_l Z q) pq).2)
    intro t tx
    obtain ⟨a,aw,b,bw,pr⟩ := fx.1 t tx
    exact ha_kpair_l Z (ha_ordinal_l Z false q ((hw.isOrdinal K).mem aw)) (ha_ordinal_l Z false q ((hw.isOrdinal K).mem bw)) pr
  obtain ⟨r,rc⟩ := constant_section Z x real
  have cv := (constant_value_iff Z hw dc qpar u cc).mpr (show ∃ f : Section I Q,
    (∀ i : Index I, val f i = x) ∧ (fullMap Z hw dc qpar u cc).map (germ u.1 f) =
      (fullMap Z hw dc qpar u cc).map (germ u.1 r) from ⟨r,rc,rfl⟩)
  exact ⟨r,rc,(constant_real Z hw dc qpar u cc fx cv).symm⟩

/-- An actual all-ordinal product ground with an internal copy of the
requested real and identical images of every old section. -/
theorem real_enrichment {x : M.Domain} (fx : Fn0_d w w x) :
    ∃ (A Q : M.Domain) (qpar : Fn0_d I A Q) (en : Enrichment I F x Q) (r : Section I Q),
      (∀ i : Index I, val r i=x) ∧ (fullMap Z hw dc qpar u cc).map (germ u.1 r)=x ∧
      ∀ f : Section I F, (fullMap Z hw dc qpar u cc).map (germ u.1 (promote Z en f)) =
        (fullMap Z hw dc params u cc).map (germ u.1 f) := by
  obtain ⟨A,Q,qpar,en⟩ := enrichment_exists Z params x
  obtain ⟨r,rc,rv⟩ := enriched_real Z hw dc u cc qpar en fx
  exact ⟨A,Q,qpar,en,r,rc,rv,promote_same Z hw dc params u cc qpar en⟩

#print axioms promote_same
#print axioms real_enrichment
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
