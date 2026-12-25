import UltimateL_WoodinIssue30CaptureExtend
/-!
# Steel 6.7: a strictly increasing repair history must stop

The first ordinal missed by a countable elementary hull of the
history would have its height already inside the hull. The inverse
table therefore recovers that very ordinal, a contradiction.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}

set_predicate Back / back_m (s δ j) in M using C,Z.1 :=
  ⟪∀ e Y, Row(s,e,δ,Y) → Formula.satisfies_extensionalEq_iff_eq(e,j)⟫

variable {C} {s i j e p q r : M.Domain}

namespace Trail
variable (run : Trail C w A U H X s i)
include run

theorem distinct (r : Row C s j δ Y) (t : Row C s e δ W) : j = e := by
  rcases run.1.1.wellOrder.linear.compare j (run.stage r) e (run.stage t) with eq|lt|gt
  · exact Z.1.eq_of_same_members _ _ eq
  · exact False.elim (KP.mem_irrefl_d k δ ((run.row t).2.2 j δ Y lt r).1)
  · exact False.elim (KP.mem_irrefl_d k δ ((run.row r).2.2 e δ W gt t).1)

theorem inverse :
    ∃ B P, M.IsSetFunctionFromTo I P A B ∧
      ∀ j δ Y, Row C s j δ Y → M.PairMember I δ j P := by
  classical
  let φ : BinarySchema 1 := ⟨closedₛ back_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => s,fun _ => s⟩
  have read δ j : φ.denote ρ δ j ↔ Back C s δ j := by
    simp only [φ,schema_eval,back_sat_l C];rfl
  obtain ⟨B,F,fn,h⟩ := ZFC.collect_choice_l I C φ ρ A (by
    intro δ _
    by_cases hit : ∃ j Y, Row C s j δ Y
    · obtain ⟨j,Y,r⟩ := hit
      exact ⟨j,(read δ j).mpr fun _ _ t => run.distinct t r⟩
    · exact ⟨δ,(read δ δ).mpr fun e W t => False.elim (hit ⟨e,W,t⟩)⟩)
  refine ⟨B,F,fn,?_⟩
  intro j δ Y r
  obtain ⟨e,_,he⟩ := fn.2.2 δ (run.row r).1.1
  obtain rfl := (read δ e).mp (h δ e he) j Y r
  exact he

theorem stops (hw : M.IsOmega w) (count : M.CardinalLessOrEqual I X w)
    (hi : M.IsHartogsNumber I i w) : False := by
  obtain ⟨F,B,fn,_,vals⟩ := run.graph
  obtain ⟨D,P,rev,idx⟩ := run.inverse
  let a : Fin 4 → M.Domain := fun j => [w,X,F,P].get j
  obtain ⟨A₀,fin,read⟩ := ZF.finite_params_l I Z hw a
  obtain ⟨κ,L,reg,above,her,al⟩ := ZFC.h_cover_l I C hw A₀
  have tr := ZF.h_transitive_l I Z her
  have cover := tr A₀ al
  obtain ⟨c,R,model,rel⟩ := smdl_membership_l I Z (X:=L)
    ⟨w,cover w ((read w).mpr ⟨0,rfl⟩)⟩
  obtain ⟨u,D₀,S,T₀,E,G₀,N,sk,hull,small,hun,full⟩ :=
    ssk_hull_l I C hw model cover (ZF.finite_countable_l I Z hw fin)
  obtain ⟨d,Q,sub,el⟩ := selem_of_skolem_l I Z hw model sk.codes hull.2.1 hun full
  have par (j) : M.mem (a j) N := hull.1 _ ((read _).mpr ⟨j,rfl⟩)
  have whole {y : M.Domain} := ch_countable_subset_l C hw reg above her ⟨model,rel⟩ sub el (par 0) (A:=y)
  obtainₛ J, diff := ⟪z ∈ i | ¬ z ∈ N⟫ using I
  have ne : ∃ j, M.mem j J := by
    apply Classical.byContradiction
    intro none
    have incl : M.MemberSubset i N := fun z hz => Classical.byContradiction fun no =>
      none ⟨z,(diff z).mpr ⟨hz,no⟩⟩
    obtainₛ g, hg := ⟪i ↪ N⟫ using I via incl
    obtain ⟨f,hf⟩ := small
    exact KP.mem_irrefl_d k i ((hi.2 i hi.1).mpr (ZF.exists_compositionInjection Z I hg hf))
  obtain ⟨j,hj,least⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨ji,notin⟩ := (diff j).mp hj
  obtain ⟨δ,Y,r⟩ := run.lookup ji
  have dn : M.mem δ N := by
    rcases (run.row r).2.1 with dx|⟨e,ε,W,ej,t,dw⟩
    · exact whole (par 1) count δ dx
    · have en : M.mem e N := Classical.byContradiction fun no =>
        least e ((diff e).mpr ⟨run.stage t,no⟩) ej
      have wn := mh_function_value_mem_l Z hw tr ⟨model,rel⟩ sub el (par 2) en
        (fn0_of_function_l k fn) (vals e ε W t)
      exact whole wn (run.row t).1.2.2.1 δ dw
  exact notin (mh_function_value_mem_l Z hw tr ⟨model,rel⟩ sub el (par 3) dn
    (fn0_of_function_l k rev) (idx j δ Y r))

end Trail

theorem capture (a : Heights C w A U Λ) (hw : M.IsOmega w) (base : Base C w χ H X)
    (book : Book C w A U T G) (tx : M.mem T X) (gx : M.mem G X) :
    Success C w A U H X := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨μ,hμ⟩ := ZF.exists_hartogsNumber Z I w
  obtain ⟨s,run⟩ := long_search a hw base book tx gx fail hμ
  exact run.stops hw base.count hμ

#print axioms capture
end UltimateL.Intro.WeakCollapse.Steel67
