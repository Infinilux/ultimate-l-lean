import UltimateL_WoodinIssue30CollapsedComparison
/-!
# Issue 30: reflected small-shell comparison

Choose one reflection list before the parameters, a single reflected
rank for the whole package, and the first actual collapse before the
factor image. Every later elementary image containing the first hull
uses that same bounded ground and inverse collapse.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w X Y : V.Domain} {Φ : List Lr_formula}


noncomputable def reflectList (L : List Request) (extra : List Lr_formula) :=
  supportRequest :: realRequest :: (L.map question ++ extra)

open Relative
theorem shell_comparison (hw : V.IsOmega w) (ψ : Rt_form_m 4) :
    ∃ L : List Request, ∀ (pack : V.Domain) (extra : List Lr_formula),
      let F := reflectList L extra
      ∃ θ H c R, V_d I θ H ∧ V.IsLimitOrdinal θ ∧ V.mem w θ ∧ H_d I θ H ∧
        V.mem pack H ∧ Smem_d I c H R ∧ (∀ q ∈ F, Lr_reflect_d q.2.val H) ∧
        ∀ X b Q, Ssub_d I c b H R X Q → Selem_d I w c b →
          V.MemberSubset w X → V.mem w X →
          ∃ W P, Lr_map_d k w W P F ∧ V.IsSetBijectionFromTo I P W X ∧
            ∀ Y d U, Ssub_d I c d H R Y U → Selem_d I w c d → V.MemberSubset X Y →
              ∃ D : Collapses C w X Y F, D.W = W ∧ D.P = P ∧
                ∃ j : D.left.Domain → D.right.Domain,
                  (∀ x, Entry_d V x.val (j x).val D.J) ∧ D.ComesBack L ψ j := by
  obtain ⟨L,works⟩ := finite_comparison ψ
  refine ⟨L,?_⟩
  intro pack extra F
  obtain ⟨θ,H,rank,lim,high,hered,px,refl'⟩ := ZFC.lr_hereditary_l C hw F pack
  obtain ⟨c,R,model⟩ := smdl_membership_l I Z (X:=H) ⟨pack,px⟩
  refine ⟨θ,H,c,R,rank,lim,high,hered,px,model,refl',?_⟩
  intro X b Q first el numbers wx
  have tr := v_transitive_l I rank
  obtain ⟨W,P,ground,ontoW,_⟩ := ZFC.lr_map_of_hull_l C hw lim high hered tr model first el
    refl' numbers wx
  refine ⟨W,P,ground,ontoW,?_⟩
  intro Y d U second el' inc
  obtain ⟨K,S,tower,ontoK,_⟩ := ZFC.lr_map_of_hull_l C hw lim high hered tr model second el'
    refl' (fun i iw => inc _ (numbers _ iw)) (inc _ wx)
  obtain ⟨D,ew,ep,_⟩ := make_collapses C ground tower ontoW ontoK inc
  refine ⟨D,ew,ep,D.compare hw works ?_ (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  intro q h
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))

#print axioms shell_comparison
end UltimateL.Intro.WeakCollapse.FiniteShell
