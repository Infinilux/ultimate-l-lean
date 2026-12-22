import UltimateL_WoodinHomStarQueryTransport
import YesMetaZFC.SetTheory.InnerModel.OD.Graph

/-! # Canonical ordinal queries from bounded filters

The decoder is checked on the actual OD function, not by identifying
two cumulative ranks. Its graph is an independently defined fixed
recipe: from `(Γ,b)`, form the set of points in the union of `Γ` that
satisfy one fixed bounded formula with parameters `Γ,b`. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v t
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def boundedFilterEnv (Γ b d : M.Domain) : Env M 2 :=
  ⟨Fin.cases Γ (fun _ => b),fun _ => d⟩

noncomputable def boundedFilterRecipe (φ : UnarySchema 2) : BinarySchema 0 := {
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]; exact pred_m_freeClosed _ _ _ (Fin.cases rfl (fun _ => rfl)) rfl] .existsE (.existsE (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
    (.forallE (.iff (.mem .newest (.bound 3))
      (.conj (Formula.existsMem (.bound 2) (.mem (.bound 1) .newest))
        (pred_m φ (Fin.cases (.bound 2) (fun _ => .bound 1)) .newest)))))) }

include Z in
theorem boundedFilterRecipe_read (φ : UnarySchema 2) (ρ : Env M 0) (p A : M.Domain) :
    (boundedFilterRecipe φ).denote ρ p A ↔
      ∃ Γ b, KPair_d M p Γ b ∧ ∀ x, M.mem x A ↔
        (∃ C, M.mem C Γ ∧ M.mem x C) ∧ φ.denote ⟨Fin.cases Γ (fun _ => b),ρ.free⟩ x := by
  simp only [boundedFilterRecipe,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    kpair0_sat_l Z.1,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,pred_sat_l]
  apply exists_congr
  intro Γ
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr Iff.rfl
  apply Iff.of_eq
  apply congrArg (fun η : Env M 2 => Formula.satisfies (η.push x) φ.code.erase)
  apply (Env.mk.injEq ..).mpr
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩

include Z in
private theorem boundedFilterRecipe_unique (φ : UnarySchema 2) (ρ : Env M 0) (p A B : M.Domain)
    (a : (boundedFilterRecipe φ).denote ρ p A) (b : (boundedFilterRecipe φ).denote ρ p B) : A = B := by
  obtain ⟨Γ,c,pa,readA⟩ := (boundedFilterRecipe_read Z φ ρ p A).mp a
  obtain ⟨Γ',c',pb,readB⟩ := (boundedFilterRecipe_read Z φ ρ p B).mp b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pb
  exact Z.1.eq_of_same_members A B fun x => (readA x).trans (readB x).symm

/-- Build the actual partial function at any designated internal rank
and obtain an actual canonical ordinal index for that function. -/
theorem exists_bounded_filter_code (φ : UnarySchema 2) (ρ : Env M 0)
    {θ V : M.Domain} (rank : V_d I θ V) :
    ∃ q F, M.IsOrdinal q ∧ Od_eval_d I q F ∧ M.IsSetFunction I F ∧
      Od_graph_d I (boundedFilterRecipe φ) ρ V F := by
  let ψ := boundedFilterRecipe φ
  obtain ⟨F,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ V
  have graph : Od_graph_d I ψ ρ V F := ⟨rel.1,read⟩
  have od : Od_d F := by
    apply od_of_unique_l Z (od_graph_s ψ) (ρ.push θ)
      (Fin.cases (v_ordinal_l I rank) (fun i => i.elim0))
    intro G
    refine (od_graph_schema_l I Z.1 ψ ρ θ G).trans ⟨?_,fun g => g.symm ▸ ⟨V,rank,graph⟩⟩
    rintro ⟨W,w,gw⟩
    obtain rfl := ZF.v_unique_l I Z w rank
    exact gw.1.eq_of_pairMember_iff Z.1 rel.1 (fun u y => (gw.2 u y).trans (read u y).symm)
  obtain ⟨q,hq⟩ := (od_code_range_l I Z).mp od
  exact ⟨q,F,od_eval_ordinal_l I Z hq,hq,⟨rel.1,fun u A B a b =>
    boundedFilterRecipe_unique Z φ ρ u A B ((read u A).mp a).2.2 ((read u B).mp b).2.2⟩,graph⟩

/-- This certificate checks the decoded function and the graph's fixed
recipe, not the `OneCode` answer or any pointwise agreement statement. -/
def BoundedFilterCode (φ : UnarySchema 2) (R Γ b q : M.Domain) : Prop :=
  ∃ θ V p F, V_d I θ V ∧ M.mem R V ∧ M.mem p V ∧ KPair_d M p Γ b ∧
    Od_eval_d I q F ∧ M.IsSetFunction I F ∧
    Od_graph_d I (boundedFilterRecipe φ) ⟨Fin.elim0,fun _ => R⟩ V F

/-- In any bounded rank containing the real set and one paired input,
there is a canonical index certified for this entire filter recipe. -/
theorem bounded_filter_codes_available (φ : UnarySchema 2) {R Γ b θ V p : M.Domain}
    (rank : V_d I θ V) (rv : M.mem R V) (pv : M.mem p V) (pair : KPair_d M p Γ b) :
    ∃ q, M.IsOrdinal q ∧ BoundedFilterCode Z φ R Γ b q := by
  obtain ⟨q,F,ord,eval,fn,graph⟩ := exists_bounded_filter_code Z φ ⟨Fin.elim0,fun _ => R⟩ rank
  exact ⟨q,ord,θ,V,p,F,rank,rv,pv,pair,eval,fn,graph⟩

/-- The full canonical query reduces to the bounded source recipe:
separation supplies the actual answer, and uniqueness of the OD
evaluation rules out an alternate decoded answer. -/
theorem query_of_bounded_filter_code (φ : UnarySchema 2) {R Γ b q : M.Domain}
    (carrier : ∀ x, M.mem x R ↔ ∃ C, M.mem C Γ ∧ M.mem x C)
    (code : BoundedFilterCode Z φ R Γ b q) (x : M.Domain) :
    Query Z Γ b q x ↔ M.mem x R ∧ φ.denote (boundedFilterEnv Γ b R) x := by
  obtain ⟨θ,V,p,F,rank,rv,pv,pair,eval,fn,graph⟩ := code
  let η := boundedFilterEnv Γ b R
  obtain ⟨A,read⟩ := ZF.separation_exists_d Z φ η R
  have av : M.mem A V := v_subset_mem_l I rank rv (fun z za => ((read z).mp za).1)
  have defn : (boundedFilterRecipe φ).denote ⟨Fin.elim0,fun _ => R⟩ p A :=
    (boundedFilterRecipe_read Z φ _ p A).mpr ⟨Γ,b,pair,fun z =>
      (read z).trans (and_congr (carrier z) Iff.rfl)⟩
  have result : OneCode Z Γ b q A := ⟨p,pair,F,eval,fn,(graph.2 p A).mpr ⟨pv,av,defn⟩⟩
  exact ⟨fun ⟨B,hB,hx⟩ => (read x).mp (code_unique Z hB result ▸ hx),
    fun hx => ⟨A,result,(read x).mpr hx⟩⟩


section Transport
variable {N : Structure.{v}} {D : Structure.{t}} (ZN : N.Models ZF)
variable (e : FullMap M D) (f : FullMap N D)

/-- Actual pointwise alignment for the fixed bounded-filter class,
including filters using bounded quantifiers over the entire matched
pointclass. Neither rank nor the independently decoded output table
is matched as a premise. The index equality records the same address;
once both recipe certificates are checked it is not needed for truth. -/
theorem bounded_filter_query_align (φ : Delta0UnarySchema 2)
    {R Γ b q x : M.Domain} {R' Γ' b' q' y : N.Domain}
    (re : e.map R = f.map R') (ge : e.map Γ = f.map Γ') (be : e.map b = f.map b')
    (_qe : e.map q = f.map q') (xe : e.map x = f.map y)
    (carrier : ∀ z, M.mem z R ↔ ∃ C, M.mem C Γ ∧ M.mem z C)
    (carrier' : ∀ z, N.mem z R' ↔ ∃ C, N.mem C Γ' ∧ N.mem z C)
    (code : BoundedFilterCode Z φ.toUnarySchema R Γ b q)
    (code' : BoundedFilterCode ZN φ.toUnarySchema R' Γ' b' q') :
    Query Z Γ b q x ↔ Query ZN Γ' b' q' y := by
  let η := boundedFilterEnv Γ b R
  let η' := boundedFilterEnv Γ' b' R'
  have env : image_env_l e.map η = image_env_l f.map η' :=
    (Env.mk.injEq ..).mpr ⟨funext (Fin.cases ge (fun _ => be)),funext fun _ => re⟩
  have push : image_env_l e.map (η.push x) = image_env_l f.map (η'.push y) := by
    rw [image_env_push_l,image_env_push_l,env,xe]
  have localTruth : φ.toUnarySchema.denote η x ↔ φ.toUnarySchema.denote η' y := by
    simp only [schema_eval]
    exact (delta0_image_l e.map e.inj e.full φ.delta0 (η.push x)).trans
      (push.symm ▸ (delta0_image_l f.map f.inj f.full φ.delta0 (η'.push y)).symm)
  have realMem : M.mem x R ↔ N.mem y R' := e.mem.symm.trans (by rw [xe,re]; exact f.mem)
  exact (query_of_bounded_filter_code Z φ.toUnarySchema carrier code x).trans
    ((and_congr realMem localTruth).trans (query_of_bounded_filter_code ZN φ.toUnarySchema carrier' code' y).symm)

/-- Independently certified bounded recipe codes determine the same
literal answer subset in a common model, not just the same truth on
a preselected old real. -/
theorem bounded_filter_answer_align (ZD : D.Models ZF) (φ : Delta0UnarySchema 2)
    {R Γ b q A : M.Domain} {R' Γ' b' q' A' : N.Domain}
    (re : e.map R = f.map R') (ge : e.map Γ = f.map Γ') (be : e.map b = f.map b')
    (qe : e.map q = f.map q')
    (carrier : ∀ z, M.mem z R ↔ ∃ C, M.mem C Γ ∧ M.mem z C)
    (carrier' : ∀ z, N.mem z R' ↔ ∃ C, N.mem C Γ' ∧ N.mem z C)
    (code : BoundedFilterCode Z φ.toUnarySchema R Γ b q)
    (code' : BoundedFilterCode ZN φ.toUnarySchema R' Γ' b' q')
    (out : Output Z R Γ b q A) (out' : Output ZN R' Γ' b' q' A') :
    e.map A = f.map A' :=
  output_answer_images_eq Z ZN ZD e f re out out' (fun _ _ _ _ eq =>
    bounded_filter_query_align Z ZN e f φ re ge be qe eq carrier carrier' code code')

end Transport

/-- Genuine negative query as a member of the fixed bounded class. -/
noncomputable def negativeFilter : Delta0UnarySchema 2 where
  code := closedₛ .neg (.mem .newest (.bound 2))
  delta0 := deltaₛ .neg (.mem _ _)

theorem negative_filter_query_is_complement {R Γ b q : M.Domain}
    (carrier : ∀ z, M.mem z R ↔ ∃ C, M.mem C Γ ∧ M.mem z C)
    (code : BoundedFilterCode Z negativeFilter.toUnarySchema R Γ b q) (x : M.Domain) :
    Query Z Γ b q x ↔ M.mem x R ∧ ¬ M.mem x b := by
  refine (query_of_bounded_filter_code Z negativeFilter.toUnarySchema carrier code x).trans
    (and_congr_right fun _ => ?_)
  simp only [negativeFilter,schema_eval,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
  rfl

#print axioms bounded_filter_query_align
#print axioms bounded_filter_answer_align
#print axioms negative_filter_query_is_complement
#print axioms exists_bounded_filter_code
#print axioms bounded_filter_codes_available
#print axioms query_of_bounded_filter_code
end UltimateL.Intro.WeakCollapse
