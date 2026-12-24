import UltimateL_WoodinGHWoodinProductActualFactor

/-! The small factor with the *prescribed* initial point table, not just
some isomorphic chart obtained by running choice a second time. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF FilterZF Pmax
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400


variable {D U F P w S T₀ T₁ f g x y t : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d D P F) (u : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
local_alias "H₀" => model Z u.1 F
local_alias "V" => ZFC.models_zf_l (model_zfc Z params u)
local_alias "e" => fullMap Z hw dc params u cc

theorem fixed_factor (space : Fseq_space_d J w w S) (B O z L C : Section D F)
    (rows : ∀ i : Index D, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (od : ∀ i : Index D, Ob_d (param params i) i.val)
    (ba : Cba_d (kp_pair_l (ZF.modelsKP V)) (germ u.1 B) (germ u.1 O) (germ u.1 z))
    (idx : Kc_index_d J w f g) (fx : Fn0_d w w x) (fy : Fn0_d w w y) (pair : GhCodePair w f g x y t)
    (fineX : Large D U (fun i => M.mem x i.val)) (fineT : Large D U (fun i => M.mem t i.val))
    (tag₀ : ∀ (i : Index D) q, Rd_entry_d i.val q T₀ ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x)
    (tag₁ : ∀ (i : Index D) q, Rd_entry_d i.val q T₁ ↔ M.mem t i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q t)
    (genX : Generic_d H₀ (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T₀))
    (genT : Generic_d H₀ (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T₁))
    (κ : H₀.Domain) (size : H₀.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP V)) (germ u.1 B) κ) :
    FactoredPoint V e (germ u.1 B) (germ u.1 O) (germ u.1 z) κ x y (point u.1 T₀) := by
  let W₀ := V
  let order := cond_order_l H₀ W₀.1 (KP.exists_pair (ZF.modelsKP W₀)) ba.toBoolean_d
  obtain ⟨F₀,s₀,point₀,gen₀,k,g₀,yes₀,add₀,fix₀,_⟩ :=
    bare_marked_point Z hw dc params u cc space B O z L C rows od ba fx fineX tag₀ genX
  obtain ⟨F₁,s₁,_,gen₁,j,g₁,yes₁,add₁,fix₁,read₁⟩ :=
    bare_marked_point Z hw dc params u cc space B O z L C rows od ba pair.1 fineT tag₁ genT
  obtain ⟨⟨i,agree⟩,add⟩ := adjoined_pair Z e k j hw idx fx fy pair add₀ add₁
  obtain ⟨Q,T,b,μ,A,bound,order',size',small,top,hit,gen',l,fix',⟨m,fwd⟩,n,bwd⟩ :=
    native_factor Z W₀ e ba.toBoolean_d order gen₁ gen₀ s₁ s₀ j k fix₁ fix₀ read₁ ⟨g₁,yes₁⟩
      ⟨i.map g₀,(agree g₀).trans yes₀⟩ (fun a => ⟨i.map a,agree a⟩) size
  refine ⟨F₀,s₀,point₀,gen₀,k,add₀,fix₀,Q,T,b,μ,A,bound,order',size',small,top,hit,gen',l,?_,fix'⟩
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

#print axioms fixed_factor
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
