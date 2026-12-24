import UltimateL_WoodinGHLarsonCompareRootTruth
import UltimateL_WoodinGHLarsonNormalizeImage

/-! The genuine comparison-shaped Boolean packet is compiled in the
same L[S] as the original tables. Its normalized source reads the
identical target E on all ambient reals; neither S nor E is changed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_option maxHeartbeats 5400000 in
theorem gh_larson_native_source_of_comparison_row
    {w R E S A₀ δ Words T H L F Q C D : M.Domain}
    (real : Baire_d I w R) (base : Seed (M:=M) S S A₀)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d I w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F Q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ Q ∧ La_d A₀ C ∧ La_d A₀ D)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhPrefixLess Z w δ Words T H L F Q C D x)) :
    ∃ ν X G A B r, GhLarsonBooleanSource Z w R E ν Words X G A B r ∧
      La_d A₀ Words ∧ La_d A₀ X ∧ La_d A₀ G ∧ La_d A₀ A ∧ La_d A₀ B ∧ La_d A₀ r := by
  let N := relativeModel Z A₀
  let W := la_model_zf_l A₀ Z base.transitive
  let K₀ := ZF.modelsKP W
  let J₀ := kp_pair_l K₀
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z base.transitive).inj,(la_inner_l Z base.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A₀ Kpi base.transitive (real.1.isOrdinal K)⟩
  let δ₀ : N.Domain := ⟨δ,la_ordinal_l A₀ Kpi base.transitive ord⟩
  let T₀ : N.Domain := ⟨T,fields.1⟩
  let H₀ : N.Domain := ⟨H,fields.2.1⟩
  let L₀ : N.Domain := ⟨L,fields.2.2.1⟩
  let F₀ : N.Domain := ⟨F,fields.2.2.2.1⟩
  let Q₀ : N.Domain := ⟨Q,fields.2.2.2.2.1⟩
  let C₀ : N.Domain := ⟨C,fields.2.2.2.2.2.1⟩
  let D₀ : N.Domain := ⟨D,fields.2.2.2.2.2.2⟩
  have wo : N.IsOmega w₀ := la_omega_l A₀ Z base.transitive real.1
  have od : N.IsOrdinal δ₀ := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr ord
  obtain ⟨S₀,sp⟩ := ZF.fseq_space_exists_l J₀ W wo w₀
  have im := image_fseq_l W Z e.map e.inj e.full wo real.1 sp
  have seqEq : e.map S₀ = Words := Z.1.eq_of_same_members _ _ fun s =>
    (im s).trans (words s).symm
  have row₁ : GhLocalBooleanRow (M:=M) (e.map δ₀) (e.map S₀) (e.map T₀)
      (e.map H₀) (e.map L₀) (e.map F₀) (e.map Q₀) := seqEq.symm ▸ row
  obtain ⟨hC,fC,left⟩ := gh_larson_prefix_subgraph_exists W S₀ C₀ T₀ H₀ L₀ F₀
  obtain ⟨hD,fD,right⟩ := gh_larson_prefix_subgraph_exists W S₀ D₀ T₀ H₀ L₀ F₀
  obtain ⟨Cut,t,cut,tag,inj,mono⟩ := gh_larson_cmp_tags_exists W wo
  let ξ : Env N 8 := ⟨t,fun _ => w₀⟩
  let η := image_env_l e.map ξ
  have inCut i : N.mem (ξ.bound i) Cut := (tag i).1
  have inδ i : N.mem (ξ.bound i) δ₀ := od.transitive _ (show N.mem w₀ δ₀ from wd) _ (tag i).2
  obtain ⟨X,G,A,B,ν,on,sub,circuit⟩ :=
    gh_larson_cmp_circuit_exists W cut od ξ w₀ S₀ Q₀ hC hD L₀ fC fD
  have lifted := gh_larson_cmp_circuit_full Z W e cut od circuit
  have left' := gh_larson_prefix_subgraph_full Z W e left
  have right' := gh_larson_prefix_subgraph_full Z W e right
  have imageCut : M.IsOrdinal (e.map Cut) := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp cut
  have imageB i : M.mem (η.bound i) (e.map Cut) := e.mem.mpr (inCut i)
  have imageInj : Function.Injective η.bound := fun _ _ h => inj (e.inj h)
  have imageMono i j (lt : i<j) : M.mem (η.bound i) (η.bound j) := e.mem.mpr (mono i j lt)
  have wf := gh_larson_cmp_circuit_wf Z imageMono imageInj lifted
    (gh_larson_prefix_subgraph_wf row₁.graph.wf left')
    (gh_larson_prefix_subgraph_wf row₁.graph.wf right')
    (fun a b ab => ⟨((left'.edge a b).mp ab).1,((left'.edge a b).mp ab).2.1⟩)
    (fun a b ab => ⟨((right'.edge a b).mp ab).1,((right'.edge a b).mp ab).2.1⟩)
  obtain ⟨p,root⟩ := gh_larson_cmp_address_exists W (cut.mem (inCut 7)) (od.mem (inδ 0)) (od.mem (inδ 0))
  have px := (circuit.grid p).mpr ⟨ξ.bound 7,inCut 7,ξ.bound 0,inδ 0,ξ.bound 0,inδ 0,root⟩
  have pcode := gh_larson_cmp_address_full_push Z W e root
  have readRoot x (xr : M.mem x R) :
      M.mem x E ↔ GhLarsonNodeSat Z (e.map X) (e.map G) (e.map A) (e.map B) (e.map p) x := by
    have co : M.mem x E ↔ GhPrefixLess Z (e.map w₀) (e.map δ₀) (e.map S₀)
        (e.map T₀) (e.map H₀) (e.map L₀) (e.map F₀) (e.map Q₀) (e.map C₀) (e.map D₀) x :=
      seqEq.symm ▸ read x xr
    have readEval {V : M.Domain} (ev : Bsem_d I (e.map X) (e.map G) (e.map A) (e.map B) x V) :=
      gh_larson_cmp_root_prefix_less Z real.1 im ((real.2 x).mp xr) imageCut ord imageB imageInj
        (e.mem.mpr (inδ 0)) (e.mem.mpr (inδ 1)) row₁ left' right' lifted ev
    refine co.trans ⟨?_,?_⟩
    · intro h
      obtain ⟨V,ev,_⟩ := bsem_exists_unique_l I Z wf (e.map A) (e.map B) x
      exact ⟨V,ev,(gh_larson_cmp_truth_at Z pcode).mp ((readEval ev).mpr h)⟩
    · rintro ⟨V,ev,v⟩
      exact (readEval ev).mp ((gh_larson_cmp_truth_at Z pcode).mpr v)
  have labels a s (_ : M.mem a (e.map X)) (as' : Rd_entry_d a s (e.map B)) :
      M.mem s (e.map S₀) := ((lifted.labels a s).mp as').1
  obtain ⟨κ,X',G',A',B',r,src⟩ := gh_larson_normal_source_in_fibre
    Z W e wo sp on sub wf labels px readRoot
  exact ⟨κ.val,X'.val,G'.val,A'.val,B'.val,r.val,seqEq ▸ src,seqEq ▸ S₀.property,
    X'.property,G'.property,A'.property,B'.property,r.property⟩

#print axioms gh_larson_native_source_of_comparison_row
end UltimateL.Intro.RankMarker
