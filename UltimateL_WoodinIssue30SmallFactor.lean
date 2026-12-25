import UltimateL_WoodinIssue30EvaluationGraph
/-!
# Steel 6.6: one actual small factor for the fixed-test comparison

The arbitrary prescribed finite extra list, the original comparison
requests, the bounded generics and the actual quotient all use the same
two hulls and one map j. No matching collapse H or Hom* input is inferred.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure SmallFactor {C : M.Models ZFC} {Φ : List Lr_formula}
    (D : Collapses C w X Y Φ) (Λ V b : M.Domain) (R : List Request) (ψ : Rt_form_m 4) where
  π : D.left.Domain → M.Domain
  σ : D.right.Domain → M.Domain
  j : D.left.Domain → D.right.Domain
  ground : MapOn X Φ π
  factor : MapOn Y Φ σ
  triangle : ∀ z, σ (j z) = π z
  gp : ∀ x, Entry_d M x.val (π x) D.P
  gs : ∀ y, Entry_d M y.val (σ y) D.S
  gj : ∀ x, Entry_d M x.val (j x).val D.J
  native : D.left.Models KP
  G : M.Domain
  gw : M.MemberSubset G D.W
  selected : ∀ x : D.left.Domain, M.mem x.val G ↔ TraceFilter C w V X π x
  stages : TraceStages C w Λ V b X π native
  quotient : Presentation C w V X π native σ j
  E : M.Domain
  function : M.IsSetFunction I E
  values : ∀ f z, Entry_d M f z E ↔ ∃ r, r.graph.val = f ∧ (quotient.value r).val = z
  onto : ∀ z, M.mem z D.K ↔ ∃ f, Entry_d M f z E
  compare : D.ComesBack R ψ j

set_option maxHeartbeats 1900000 in
theorem prepared_factor (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R (towerQuestions ++ extra)
      ∃ θ H χ L B X Y, Prepared C w Λ V θ H b χ L B X ∧ M.mem pack X ∧ Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧
        M.MemberSubset X Y ∧ Image C w Λ H X Y ∧
        (∀ γ W t, M.mem γ Λ → M.mem γ X → V_d I γ W → Sp_inter_d W X t → M.mem t Y) ∧
        ∃ D : Collapses C w X Y F, Nonempty (SmallFactor D Λ V b R ψ) := by
  obtain ⟨R,works⟩ := finite_comparison ψ
  refine ⟨R,?_⟩
  intro pack extra F
  obtain ⟨θ,H,χ,L,B,X,Y,a,px,refl',el,small,sub,im⟩ :=
    small_image C hw lim wl rank cond pack F
  obtain ⟨c,r,d,Q,m,hx,ex⟩ := a.point.1
  have ey := el
  obtain ⟨c',r',e,U,m',hy,ey'⟩ := el
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 m' m
  obtain ⟨D⟩ := collapse_hulls C hw a.layer.rank a.layer.lim a.layer.hi a.layer.her m'
    refl' hx ex hy ey' sub a.numbers.2 a.numbers.1
  refine ⟨θ,H,χ,L,B,X,Y,a,px,ey,small,sub,im,
    fun _ _ _ gl gx v t => a.image_seed im gl gx v t,D,?_⟩
  have qr : ∀ q ∈ R.map question, q ∈ F :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))
  have qt : ∀ q ∈ towerQuestions, q ∈ F :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))
  have qs : OnStages F := fun q h => qt q (List.mem_append.mpr (.inr h))
  obtain ⟨π,σ,j,left,right,tri,gp,gs,gj⟩ := mapped_factors C hw D
  have native := (KPi.models_iff_l.mp D.ground.native).1
  obtain ⟨stages⟩ := a.trace_stages cond cof left qt native
  obtain ⟨h⟩ := a.presentation cond im ey sub native qs.atoms left right tri
  obtain ⟨G,gw,sel⟩ := coded_trace (V:=V) D gp
  obtain ⟨E,fn,read,onto⟩ := code_presentation (D:=D) h qs.atoms left right gp gs gw sel
  obtain ⟨j',gj',comp⟩ := D.compare hw works qr (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have same : j = j' := funext fun x => Subtype.ext (D.graph.1.2 _ _ _ (gj x) (gj' x))
  subst j'
  exact ⟨π,σ,j,left,right,tri,gp,gs,gj,native,G,gw,sel,stages,h,E,fn,read,onto,comp⟩

theorem small_factor (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R (towerQuestions ++ extra)
      ∃ θ H X Y, V_d I θ H ∧ H_d I θ H ∧ M.mem pack X ∧ M.mem Λ X ∧ M.mem V X ∧
        Point C w Λ b H X ∧ Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧
        M.MemberSubset X Y ∧ Image C w Λ H X Y ∧
        (∀ γ W t, M.mem γ Λ → M.mem γ X → V_d I γ W → Sp_inter_d W X t → M.mem t Y) ∧
        ∃ D : Collapses C w X Y F, Nonempty (SmallFactor D Λ V b R ψ) := by
  obtain ⟨R,build⟩ := prepared_factor C hw lim wl rank cond cof ψ
  refine ⟨R,?_⟩
  intro pack extra _
  obtain ⟨θ,H,χ,L,B,X,Y,a,px,ey,small,sub,im,seed,D,out⟩ := build pack extra
  exact ⟨θ,H,X,Y,a.layer.rank,a.layer.her,px,a.lambdaX,a.vX,a.point,ey,small,sub,im,
    seed,D,out⟩

#print axioms prepared_factor
#print axioms small_factor
end UltimateL.Intro.WeakCollapse.Steel66
