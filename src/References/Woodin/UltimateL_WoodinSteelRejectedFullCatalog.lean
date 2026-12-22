import UltimateL_WoodinSteelRejectedSectionRanks
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePoolQuotients

/-! An ordinary rejected real supplies unnumbered descent labels
simultaneously on an arbitrary genuine quotient catalog. Neither the
catalog size nor the later pointwise subpool is used. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => kp_pair_l (ZF.modelsKP Z)

private set_predicate ByLength / byLength_m (U F t f) in M :=
  ⟪∃ n m, Fn0_d(m,U,t) ∧ KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,f,F)⟫

include Z in
theorem steel_rejected_full_catalog (CM : M.Models ZFC) {w P Q A T θ x U C J : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct K Q w P) (words : Fseq_space_d K w Q A)
    (tree : Tree_d A T) (oθ : M.IsOrdinal θ) (budget : ¬ M.CardinalLessOrEqual K θ A)
    (fx : Fn0_d w w x) (no : ¬ Tp_projection_d K w w Q A T x)
    (chart : Rq_pool_quotients_d Z w P θ U C J) :
    ∃ K₀ S B,
      (∀ t, M.mem t K₀ ↔ (∃ m, M.mem m w ∧ Fn0_d m U t) ∧
        Rq_candidate_d w P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U θ K₀ J S B := by
  let k := ZF.modelsKP Z
  obtain ⟨S,F,rep⟩ := steel_rejected_section_representatives Z CM hw pair words tree oθ budget fx no
  obtain ⟨L,seq⟩ := ZF.fseq_space_exists_l K Z hw U
  obtain ⟨A₀,_,nodes,_⟩ := rq_candidates_l Z (P:=P) (Q:=Q) (D:=T) (x:=x) hw seq
  obtainₛ K₀,dom := ⟪t ∈ A₀ | ∃ v, v ∈ t⟫
  let ρ : Env M 2 := ⟨fun i => [F,U].get i,fun _ => w⟩
  let φ : BinarySchema 2 := {code := closedₛ (byLength_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read t f : φ.denote ρ t f ↔ ByLength (M:=M) U F t f := readₛ byLength_sat_l Z.1 ..
  obtain ⟨V,H,funH,graph⟩ := ZFC.collect_choice_l K CM φ ρ K₀ (fun t ht => by
    obtain ⟨tA,p,pt⟩ := (dom t).mp ht
    obtain ⟨m,mw,tf⟩ := (seq t).mp ((nodes t).mp tA).1
    obtain ⟨i,y,iy⟩ := tf.1.1 p pt
    have im := tf.input_mem_of_pairMember (show Rd_entry_d i y t from ⟨p,iy,pt⟩)
    obtain ⟨n,nw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z mw ⟨i,im⟩
    obtain ⟨f,_,nf⟩ := rep.function.2.1 n nw
    exact ⟨f,(read t f).mpr ⟨n,m,fn0_of_function_l k tf,suc,nf⟩⟩)
  have row {t f n l} (tf : Rd_entry_d t f H) (ft : Fn0_d l U t) (sc : M.SuccessorOf l n) :
      Rd_entry_d n f F := by
    obtain ⟨i,m,ft',sc',if'⟩ := (read t f).mp (graph t f tf)
    have eq := (fn0_function_l k ft').2.1.eq Z.1 (fn0_function_l k ft).2.1
    subst m
    have iw := (rep.function.bound_l if').1
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal k).mem iw) sc' sc
    exact if'
  have reps : Rq_common_reps_d P U θ K₀ V H := by
    refine ⟨fn0_of_function_l k funH,fun _ _ _ _ tf ft sc => rep.typed _ _ (row tf ft sc),?_⟩
    intro t t' f g n m l h u tf tg ft ft' sc sc' mu _ nm
    have cand := ((nodes t').mp ((dom t').mp (funH.input_mem_of_pairMember tg)).1).2
    obtain ⟨E,test⟩ := cand.1 m u mu
    have original := test
    obtain ⟨v,_,_,mv,ev,_⟩ := test
    have eq := (fn0_function_l k ft').1.2 m v u mv mu
    exact ⟨E,eq ▸ ev,rep.drop n m f g (row tf ft sc) (row tg ft' sc') nm t' E original⟩
  obtain ⟨S',B,labels⟩ := rq_common_labels_l Z CM hw seq nodes dom chart reps
  refine ⟨K₀,S',B,fun t => ?_,labels⟩
  have len : M.mem t L ↔ ∃ n, M.mem n w ∧ Fn0_d n U t :=
    (seq t).trans (exists_congr fun n => and_congr_right fun _ => ⟨fn0_of_function_l k,fn0_function_l k⟩)
  rw [dom,nodes,len,and_assoc]

#print axioms steel_rejected_full_catalog
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
