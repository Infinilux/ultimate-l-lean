import UltimateL_WoodinGHWoodinProductFactorNative
import UltimateL_WoodinGHWoodinProductPairHull

/-! # Actual same-model small forcing for the second real

For any two reals of the measured space, form the concrete H∞[x] and a
true generic on a poset of size at most |B∞| there. Its name extension in
the original model is the least full ZF class H∞[x][y]. This is the small
factor used in (4.1), not a supposition that the extra real is generic. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF FilterZF Pmax
open UltimateL.Sealing
variable {M H : Structure.{0}} (Z : M.Models ZF) (W : H.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

/-- The two actual filters are objects of M. The intermediate forcing's
bound lies in the same transitive range as the original bound. -/
def FactoredPoint (e : FullMap H M) (B R z κ : H.Domain) (x y : M.Domain) (pointOf : H.Domain → Prop) : Prop :=
  ∃ F : M.Domain, M.MemberSubset F (e.map B) ∧ (∀ q, M.mem (e.map q) F ↔ pointOf q) ∧
    let G := fun q => M.mem (e.map q) F
    let E := extension_l H W B R z G
    Generic_d H B R z G ∧ ∃ (k : FullMap E M) (h : Adjoined e x k),
      (∀ a c, Gval_d H B R z G a c → k.map c=e.map a) ∧
      ∃ (Q T b μ : E.Domain) (A : M.Domain), k.map μ=e.map κ ∧
      let V := ZFC.models_zf_l h.zfc
      Cond_order_d E Q T Q ∧ E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP V)) Q μ ∧
      M.MemberSubset A (k.map Q) ∧ (∀ p, E.mem p Q → Entry_d E p b T) ∧ M.mem (k.map b) A ∧
      let G' := fun q => M.mem (k.map q) A
      let E' := extension_l E V Q T Q G'
      Generic_d E Q T Q G' ∧ ∃ l : FullMap E' M, Adjoined k y l ∧
        ∀ a c, Gval_d E Q T Q G' a c → l.map c=k.map a

theorem actual_factor {w S D R U f g : M.Domain} (base : M.Domain) (hw : M.IsOmega w) (dc : Dc_d J w)
    (space : Fseq_space_d J w w S) (u : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (idx : Kc_index_d J w f g) :
    ∃ (P F : M.Domain) (params : Fn0_d D P F) (B O z L C : Section D F),
      (∀ i p, Rd_entry_d i p F ↔ M.mem i D ∧ KPair_d M p base i) ∧
      (∀ i : Index D, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i)) ∧
      let H := model Z u.1 F
      let W := ZFC.models_zf_l (model_zfc Z params u)
      let e := fullMap Z hw dc params u cc
      Cba_d (kp_pair_l (ZF.modelsKP W)) (germ u.1 B) (germ u.1 O) (germ u.1 z) ∧
      ∀ (κ : H.Domain), H.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) (germ u.1 B) κ →
      ∀ x y t, M.mem x R → M.mem t R → Fn0_d w w x → Fn0_d w w y →
      GhCodePair w f g x y t → ∃ T : M.Domain,
        (∀ i : Index D, ∀ q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) ∧
        FactoredPoint W e (germ u.1 B) (germ u.1 O) (germ u.1 z) κ x y (point u.1 T) := by
  obtain ⟨P,F,params,B,O,z,L,C,pack,rows,ba,points⟩ := gh_woodin_actual_point_product Z base hw space u fine
  let H := model Z u.1 F
  let e := fullMap Z hw dc params u cc
  let W₀ := ZFC.models_zf_l (model_zfc Z params u)
  let order := cond_order_l H W₀.1 (KP.exists_pair (ZF.modelsKP W₀)) ba.toBoolean_d
  refine ⟨P,F,params,B,O,z,L,C,pack,rows,ba,?_⟩
  intro κ size x y t xr tr fx fy pair
  have od (i : Index D) := (ob_pair_components_l Z (param params i) (ob_parameter_l Z _)
    ((pack _ _).mp (param_entry params i)).2).2
  obtain ⟨T₀,tag₀,genX⟩ := points x xr
  obtain ⟨T₁,tag₁,genT⟩ := points t tr
  have large (a : M.Domain) (ar : M.mem a R) : Large D U (fun i => M.mem a i.val) := by
    obtain ⟨A,au,all⟩ := fine a ar
    exact ⟨A,au,fun i hi => all i hi⟩
  obtain ⟨F₀,s₀,point₀,gen₀,k,g₀,yes₀,add₀,fix₀,_⟩ :=
    bare_marked_point Z hw dc params u cc space B O z L C rows od ba fx (large x xr) tag₀ genX
  obtain ⟨F₁,s₁,_,gen₁,j,g₁,yes₁,add₁,fix₁,read₁⟩ :=
    bare_marked_point Z hw dc params u cc space B O z L C rows od ba pair.1 (large t tr) tag₁ genT
  obtain ⟨⟨i,agree⟩,add⟩ := adjoined_pair Z e k j hw idx fx fy pair add₀ add₁
  obtain ⟨Q,T,b,μ,A,bound,order',size',small,top,hit,gen',l,fix',⟨m,fwd⟩,n,bwd⟩ :=
    native_factor Z W₀ e ba.toBoolean_d order gen₁ gen₀ s₁ s₀ j k fix₁ fix₀ read₁ ⟨g₁,yes₁⟩
      ⟨i.map g₀,(agree g₀).trans yes₀⟩ (fun a => ⟨i.map a,agree a⟩) size
  refine ⟨T₀,tag₀,F₀,s₀,point₀,gen₀,k,add₀,fix₀,Q,T,b,μ,A,bound,order',size',small,top,hit,gen',l,?_,fix'⟩
  refine ⟨preserves_zfc_l order' add₀.zfc gen',?_,?_,?_⟩
  · intro a
    obtain ⟨b,ab⟩ := add.ground a
    exact ⟨m.map b,(fwd b).trans ab⟩
  · obtain ⟨b,ab⟩ := add.contains
    exact ⟨m.map b,(fwd b).trans ab⟩
  · intro P V d ground contains
    obtain ⟨p,agree'⟩ := add.minimal P V d ground contains
    apply gh_larson_full_factor l d
    exact fun a => ⟨p.map (n.map a),(agree' _).trans (bwd a)⟩

#print axioms actual_factor
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
