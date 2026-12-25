import UltimateL_WoodinOrdinaryIntervals

/-!
# Internal simultaneous choice of dense charts for all the intervals

Charts are not external data for standard n. One set in M contains a
chart for each index of its ω. ZF Collection bounds the witnesses and
internal Choice selects a table. We do not assume a dense map on the
whole product in this file.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}}

set_predicate Row / row_m (L i s t) in M :=
  ⟪∃ f, entry_sat_l(i,f,L) ∧ entry_sat_l(s,t,f)⟫

set_predicate DenseGraph / denseGraph_m (X R D V B) in M :=
  ⟪(∀ s ∈ X, ∃ t, entry_sat_l(s,t,B)) ∧
    (∀ s t, entry_sat_l(s,t,B) → s ∈ X ∧ t ∈ D) ∧
    (∀ s t v, entry_sat_l(s,t,B) → entry_sat_l(s,v,B) → Formula.satisfies_extensionalEq_iff_eq(t,v)) ∧
    (∀ s u t v, entry_sat_l(s,t,B) → entry_sat_l(u,v,B) →
      entry_sat_l(s,u,R) → entry_sat_l(t,v,V)) ∧
    (∀ s u t v, entry_sat_l(s,t,B) → entry_sat_l(u,v,B) →
      cmp_sat_l(D,V,D,t,v) → cmp_sat_l(X,R,X,s,u)) ∧
    (∀ t ∈ D, ∃ s v, entry_sat_l(s,v,B) ∧ entry_sat_l(v,t,V))⟫

set_predicate LowerTail / lowerTail_m (K₀ P D V) in M :=
  ⟪(∀ t, t ∈ D ↔ t ∈ P ∧ ∀ v ∈ t, ¬ FrontCell(K₀,v)) ∧
    ∀ t v, entry_sat_l(t,v,V) ↔ t ∈ D ∧ v ∈ D ∧ v ⊆ t⟫

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate OrdinaryPoset / ordinaryPoset_m (w β K P S) in M using I, Z.1 :=
  ⟪Formula.satisfies_isCartesianProduct_iff(K,β,w) ∧
    (∀ t, t ∈ P ↔ Fn_d(w,K,β,t) ∧ LevyValues(w,β,t)) ∧
    ∀ t v, entry_sat_l(t,v,S) ↔ t ∈ P ∧ v ∈ P ∧ v ⊆ t⟫

set_predicate SeqOrder / seqOrder_m (w κ X R) in M using I, Z.1 :=
  ⟪fseq_space_sat_l(w,κ,X) ∧ ∀ s u, entry_sat_l(s,u,R) ↔ s ∈ X ∧ u ∈ X ∧ u ⊆ s⟫

set_predicate Chart / chart_m (w A i B) in M using I, Z.1, Z :=
  ⟪∃ j κ α β K₀ P₀ S₀ K₁ P₁ S₁ D V X R,
    j ∈ w ∧ (∀ v, v ∈ j ↔ v ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(v,i)) ∧
    entry_sat_l(i,κ,A) ∧ Cut(A,i,α) ∧ Cut(A,j,β) ∧
    OrdinaryPoset(w,α,K₀,P₀,S₀) ∧ OrdinaryPoset(w,β,K₁,P₁,S₁) ∧
    LowerTail(K₀,P₁,D,V) ∧ SeqOrder(w,κ,X,R) ∧ DenseGraph(X,R,D,V,B)⟫

private noncomputable def chartSchema : BinarySchema 2 :=
  ⟨closedₛ chart_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
private def chartEnv (w A : M.Domain) : Env M 2 :=
  ⟨fun i => [w,A].get i,fun _ => w⟩
private theorem readChart (w A i B : M.Domain) :
    chartSchema.denote (chartEnv w A) i B ↔ Chart Z w A i B := by
  simp only [chartSchema,schema_eval,chart_sat_l Z]
  rfl

include Z in
theorem DenseGraph.iff_native {X R D V B : M.Domain} :
    DenseGraph (M:=M) X R D V B ↔ Dmap_d X R X D V D B := by
  have ne {x y : M.Domain} (h : M.mem x y) : x ≠ y :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) y (eq ▸ h)
  constructor
  · rintro ⟨total,dom,fn,mono,comp,dense⟩
    exact ⟨fun s hs _ => total s hs,fun s t st => let d := dom s t st
      ⟨⟨d.1,ne d.1⟩,d.2,ne d.2⟩,fn,mono,comp,fun t ht _ => dense t ht⟩
  · intro h
    exact ⟨fun s hs => h.total s hs (ne hs),fun s t st =>
      ⟨(h.domain s t st).1.1,(h.domain s t st).2.1⟩,h.functional,h.mono,h.compat,
      fun t ht => h.dense t ht (ne ht)⟩

/-- Everything needed about the individual maps, produced below from
the sequence itself. Each map is a set belonging to the ground. -/
structure OrdinaryTable (w δ A L : M.Domain) (α : M.Domain → M.Domain) : Prop where
  ladder : Ladder Z w δ A
  cuts : ∀ i, M.mem i w → M.mem (α i) δ ∧ Cut (M:=M) A i (α i)
  rows : ∀ i, M.mem i w → ∃ j κ K₀ P₀ S₀ K₁ P₁ S₁ D V X R B,
    M.mem j w ∧ M.SuccessorOf j i ∧ Entry_d M i κ A ∧
    Levy Z w (α i) K₀ P₀ S₀ ∧ Levy Z w (α j) K₁ P₁ S₁ ∧
    OrdinaryTail K₀ P₁ D V ∧ Fseq_space_d I w κ X ∧
    (∀ s u, Entry_d M s u R ↔ M.mem s X ∧ M.mem u X ∧ M.MemberSubset u s) ∧
    Dmap_d X R X D V D B ∧ (∀ s t, Row (M:=M) L i s t ↔ Entry_d M s t B)

variable (C : M.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {w δ A : M.Domain} (a : Ladder W w δ A)
include a

private theorem chart_at {α : M.Domain → M.Domain}
    (cuts : ∀ i, M.mem i w → M.mem (α i) δ ∧ Cut (M:=M) A i (α i))
    (i : M.Domain) (iw : M.mem i w) : ∃ B, Chart W w A i B := by
  obtain ⟨κ,_,ik⟩ := a.seq.2.2 i iw
  obtain ⟨j,js,jw⟩ := a.omega.1.2 i iw
  have card := a.card i κ ik
  obtain ⟨ak,succ⟩ := Ladder.next C a js ik (cuts i iw).2 (cuts j jw).2
  obtain ⟨K₀,P₀,S₀,low⟩ := levy_exists W w (α i)
  obtain ⟨K,P,S,mid⟩ := levy_exists W w κ
  obtain ⟨K₁,P₁,S₁,high⟩ := levy_exists W w (α j)
  obtain ⟨Bm,Sm,front⟩ := ordinary_tail_exists C K₀ P
  obtain ⟨Br,Sr,row⟩ := ordinary_tail_exists C K P₁
  obtain ⟨D,V,tail⟩ := ordinary_tail_exists C K₀ P₁
  obtain ⟨X,R,space,seq,order⟩ := fseq_collapse_order_l W a.omega κ
  obtain ⟨B,dense⟩ := ordinary_whole_tail_dense C low mid high front row tail a.omega
    (a.height.mem (cuts j jw).1) card succ ak space seq order
  exact ⟨B,j,κ,α i,α j,K₀,P₀,S₀,K₁,P₁,S₁,D,V,X,R,jw,fun v => (js v).trans
    (or_congr_right ⟨W.1.eq_of_same_members v i,fun e => e ▸ (fun _ => Iff.rfl)⟩),
    ik,(cuts i iw).2,(cuts j jw).2,
    ⟨low.positions,low.conditions,low.order⟩,⟨high.positions,high.conditions,high.order⟩,
    ⟨tail.conditions,tail.order⟩,⟨space,order⟩,(DenseGraph.iff_native W).mpr dense⟩

/-- Internal chart selection, with no given product→collapse map. -/
theorem ordinary_table_exists :
    ∃ L α, OrdinaryTable W w δ A L α := by
  obtain ⟨α,cuts⟩ := Ladder.cuts C a
  have total (i) (iw : M.mem i w) : ∃ B, chartSchema.denote (chartEnv w A) i B := by
    obtain ⟨B,h⟩ := chart_at C a cuts i iw
    exact ⟨B,(readChart W w A i B).mpr h⟩
  obtain ⟨Y,collect⟩ := ZF.collection_exists_d W chartSchema (chartEnv w A) w total
  obtain ⟨L,fn,read⟩ := ZFC.uniformize_formula_l J C chartSchema (chartEnv w A) collect
  refine ⟨L,α,a,cuts,?_⟩
  intro i iw
  obtain ⟨B,_,ib⟩ := fn.2.2 i iw
  obtain ⟨j,κ,l,r,K₀,P₀,S₀,K₁,P₁,S₁,D,V,X,R,jw,js,ik,ci,cj,
    ⟨pos,cond,ord⟩,⟨pos',cond',ord'⟩,⟨sub,rel⟩,⟨space,order⟩,dense⟩ :=
    (readChart W w A i B).mp (read i B ib)
  have el := W.1.eq_of_same_members l (α i) (fun x => (ci x).trans ((cuts i iw).2 x).symm)
  have er := W.1.eq_of_same_members r (α j) (fun x => (cj x).trans ((cuts j jw).2 x).symm)
  subst l r
  refine ⟨j,κ,K₀,P₀,S₀,K₁,P₁,S₁,D,V,X,R,B,jw,fun v => (js v).trans
    (or_congr_right ⟨fun e => e ▸ (fun _ => Iff.rfl),W.1.eq_of_same_members v i⟩),
    ik,⟨pos,cond,ord⟩,⟨pos',cond',ord'⟩,⟨sub,rel⟩,space,order,
    (DenseGraph.iff_native W).mp dense,?_⟩
  intro s t
  exact ⟨fun ⟨f,hf,st⟩ => fn.1.2 i f B hf ib ▸ st,fun st => ⟨B,ib,st⟩⟩

#print axioms ordinary_table_exists
end UltimateL.Intro.WeakCollapse.ProductLevy
