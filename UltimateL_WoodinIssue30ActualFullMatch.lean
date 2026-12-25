import UltimateL_WoodinIssue30OrdinaryNames
/-!
# Steel 6.5 within the 6.6 small factor: one full-length generic

No external enumeration, well-foundedness, or standard omega. Both
kinds of name evaluations concern the same K, the same restricted
towers, and the same full ordinary generic.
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


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


noncomputable def ordinaryQuestions : List Lr_formula := [ordinaryQ,standardQ,prefixQ]

theorem actual_full_match (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R (towerQuestions ++ (realQuestions ++ (tableQ :: (ordinaryQuestions ++ extra))))
      ∃ θ H χ L B X Y, Prepared C w Λ V θ H b χ L B X ∧ M.mem pack X ∧
        Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
        Image C w Λ H X Y ∧ ∃ (D : Collapses C w X Y F) (s : SmallFactor D Λ V b R ψ)
          (Q : D.right.Domain) (qs : OnStages F), Formula.satisfies
            (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m ∧
          ∃ A P S G, s.FullMatch Q A P S G ∧
            (∀ z, M.mem z Q.val ↔ Fn0_d (M:=M) w w z ∧ s.FromExtension hw qs z) ∧
            (∀ z, M.mem z Q.val ↔ Fn0_d (M:=M) w w z ∧ s.LevyValue hw qs G z) := by
  obtain ⟨R,build⟩ := actual_tower_reals C hw lim wl rank cond cof ψ
  refine ⟨R,?_⟩
  intro pack extra F
  obtain ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,D,s,Q,qs,act,mem⟩ :=
    build pack (ordinaryQuestions ++ extra)
  have tests : ∀ q ∈ ordinaryQuestions, q ∈ F := fun q h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h))))))))))
  have byTable z : M.mem z Q.val ↔ Fn0_d (M:=M) w w z ∧ s.ByTable z :=
    (mem z).trans (and_congr_right fun real => (s.by_extension hw qs z real).symm)
  obtain ⟨A,P,S,G,h⟩ := s.match_full hw qs lim
    (tests _ (by simp [ordinaryQuestions])) (tests _ (by simp [ordinaryQuestions]))
    (tests _ (by simp [ordinaryQuestions])) p.point.2.1 small act byTable
  exact ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,D,s,Q,qs,act,A,P,S,G,h,mem,h.values hw qs⟩

#print axioms actual_full_match
end UltimateL.Intro.WeakCollapse.Steel66
