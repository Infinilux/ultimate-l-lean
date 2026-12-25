import UltimateL_WoodinIssue30DirectedSeeds
/-!
# Steel 6.6: actual factor image on the same captured X

This is the set of values f(X ∩ V_γ), for the genuine functions
of X on P_{ω₁}(V_γ). In particular it is not an unspecified
elementary submodel containing X.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {B D L J b t γ η : M.Domain}


set_predicate Image / image_m (w Λ H X Y) in M using C,I,Z.1 :=
  ⟪∀ z, z ∈ Y ↔ ∃ γ ∈ Λ, γ ∈ X ∧ ∃ W D t, v_sat_l(γ,W) ∧ CountPart(w,W,D) ∧
    Sp_inter_d(W,X,t) ∧ ∃ f ∈ X, Fn0_d(D,H,f) ∧ Rd_entry_d(t,z,f)⟫

variable {C}
namespace Prepared
variable (a : Prepared C w Λ V θ H b χ L B X)
include a

theorem image :
    ∃ Y, Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
      Image C w Λ H X Y := by
  obtain ⟨Y,ey,cy,xy,ran⟩ := a.directed
  refine ⟨Y,ey,cy,xy,fun z => (ran z).trans ?_⟩
  constructor
  · rintro ⟨γ,U,⟨gl,gx,W,D,t,rank,part,trace,eval⟩,zu⟩
    exact ⟨γ,gl,gx,W,D,t,rank,part,trace,(eval z).mp zu⟩
  · rintro ⟨γ,gl,gx,W,D,t,rank,part,trace,h⟩
    obtain ⟨U,ev⟩ := mh_eval_exists_l Z D H X t
    exact ⟨γ,U,⟨gl,gx,W,D,t,rank,part,trace,ev⟩,(ev z).mpr h⟩

theorem image_seed (y : Image C w Λ H X Y) (gl : M.mem γ Λ) (gx : M.mem γ X)
    (rank : V_d I γ W) (tr : Sp_inter_d W X t) : M.mem t Y := by
  obtain ⟨W',D,v,p,_,_⟩ := a.supports γ gl gx
  obtain rfl := ZF.v_unique_l I Z v rank
  obtain ⟨U,ev⟩ := mh_eval_exists_l Z D H X t
  have s : Slice C w Λ H X γ U := ⟨gl,gx,W',D,t,v,p,tr,ev⟩
  have tu := (a.evaluate s).2.2.2 W' t v tr
  exact (y t).mpr ⟨γ,gl,gx,W',D,t,v,p,tr,(ev t).mp tu⟩

end Prepared

/-- The required background, first hull and exact second hull are all outputs. -/
theorem small_image (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (pack : M.Domain) (Φ : List Lr_formula) :
    ∃ θ H χ L B X Y, Prepared C w Λ V θ H b χ L B X ∧ M.mem pack X ∧
      (∀ q ∈ Φ, Lr_reflect_d q.2.val H) ∧ Bh_elem_d I w H Y ∧
      M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧ Image C w Λ H X Y := by
  obtain ⟨θ,H,a,ph,reflect⟩ := wide C hw V pack Φ
  obtain ⟨S,fin,read⟩ := ZF.finite_params_l I Z hw (fun _ : Fin 1 => pack)
  obtain ⟨χ,L,B,X,setup,sb⟩ := prepare C hw lim wl rank cond a (ZF.finite_countable_l I Z hw fin)
  obtain ⟨Y,el,small,sub,eval⟩ := setup.image
  have px := (setup.trace pack).mpr ⟨sb _ ((read pack).mpr ⟨0,rfl⟩),ph⟩
  exact ⟨θ,H,χ,L,B,X,Y,setup,px,reflect,el,small,sub,eval⟩


end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative

variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem captured_comparison (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R extra
      ∃ θ H X Y, V_d I θ H ∧ H_d I θ H ∧ M.mem pack X ∧ M.mem Λ X ∧ M.mem V X ∧
        Point C w Λ b H X ∧ Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧
        M.MemberSubset X Y ∧ Image C w Λ H X Y ∧
        (∀ γ W t, M.mem γ Λ → M.mem γ X → V_d I γ W → Sp_inter_d W X t → M.mem t Y) ∧
        ∃ D : Collapses C w X Y F, ∃ j : D.left.Domain → D.right.Domain,
          (∀ x, Entry_d M x.val (j x).val D.J) ∧ D.ComesBack R ψ j := by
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
  refine ⟨θ,H,X,Y,a.layer.rank,a.layer.her,px,a.lambdaX,a.vX,a.point,ey,small,sub,im,
    fun _ _ _ gl gx v t => a.image_seed im gl gx v t,D,D.compare hw works ?_
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  intro q h
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))

#print axioms small_image
#print axioms Prepared.image_seed
#print axioms captured_comparison
end UltimateL.Intro.WeakCollapse.Steel66
