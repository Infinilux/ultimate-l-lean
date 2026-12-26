import UltimateL_WoodinOrdinaryPoolCoordinate
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget

/-! # One closed native copy source for every probe height

Use a separate nonempty tag for the supplied tree and the empty tag for
the budget. The same old pool is counted once in the actual collapse;
as the target strength increases the countable-closed embeddings may
change, but their critical point and bounded-stage pool do not.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate SteelTreeTag / steelTreeTag_m (w δ Q T r) in M :=
  ⟪∃ p, kpair_sat_l(r,w,p) ∧ ColumnNode(w,δ,Q,T,p)⟫

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E)

include hi g in
/-- A common lower collapse counts the complete old pool for a *single*
critical point. All stronger native targets are internally countably
closed, and read the supplied tree's tagged predicate exactly on their
strength window. In particular, this is not a claim of an embedding of
the entire external universe, or of a complement for the whole tree. -/
theorem steel_closed_reflecting_pool
    {Q T η : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ) (ηδ : M.mem η δ)
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    ∃ X A κ pool, V_d I δ X ∧ M.mem η κ ∧ M.mem κ δ ∧
      CompletePool (M:=M) w κ pool ∧ ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e,
        M.mem κ s.α ∧
        s.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc)))
          (s.j.map pool) (s.j.map w) ∧
        ∀ ν, M.mem ν δ → ∃ L R V N S B i k, M.mem L δ ∧ M.mem κ L ∧
          M.mem ν L ∧ M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧
          V_d I L V ∧ Wd_closed_strength_d Z w κ L X R A V N S B i k ∧
          (∀ r p, M.mem r V → KPair_d M r w p →
            (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p)) := by
  have wd' := wd
  obtain ⟨v,rank,ov,vδ,reg,sl,vr,_⟩ := wd'
  have wδ := ov.eq_l Z.1 hw ▸ vδ
  have zf := Z
  obtainₛ D,hd := ⟪r ∈ rank | SteelTreeTag(w,δ,Q,T,r)⟫
  obtain ⟨f,fn,constant⟩ := fn0_constant_l (ZF.modelsKP Z) (A:=δ) ηδ
  obtain ⟨ω,X,z,A,κ,β,how,hX,empty,_,_,other,kδ,_,closed,all⟩ :=
    woodin_budget_l C wd (fn0_function_l (ZF.modelsKP Z) fn) D
  obtain rfl := how.eq_l Z.1 hw
  have eqv := ov.eq_l Z.1 how
  subst v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,strength,_⟩ := all η ηδ
  have wk := ed_critical_omega_l I Z how strength.embedding (v_transitive_l I hX)
    strength.transitive strength.critical
  have above := closed ω η wk ((constant ω η).mpr ⟨wδ,rfl⟩)
  obtain ⟨pool,good⟩ := complete_pool_exists Z how κ
  have poolX := complete_pool_rank Z how wδ reg.isLimitOrdinal hX kδ good
  obtain ⟨s,ks,count⟩ := bounded_countable_ground_rank C hi how wδ reg sl hX poolX kδ g e eg
  obtain ⟨zero,_,zw⟩ := how.1.1
  have nez : ω ≠ z := fun eq => empty zero (eq ▸ zw)
  refine ⟨X,A,κ,pool,hX,above,kδ,good,s,ks,count,?_⟩
  intro ν nδ
  obtain ⟨L,R,V,N,S,B,i,k,ld,kl,nl,_,rl,sl,rank',cert,_⟩ := all ν nδ
  refine ⟨L,R,V,N,S,B,i,k,ld,kl,nl,rl,sl,rank',cert,?_⟩
  intro r p rv rp
  have notTagged : ¬ ∃ q, KPair_d M r z q := fun ⟨q,rq⟩ =>
    nez (kpair_injective_l M rp rq).1
  have rR := ZF.v_mono_l I Z rank' vr ((v_ordinal_l I vr).transitive L ld) r rv
  have exactTag : SteelTreeTag (M:=M) ω δ Q T r ↔ ColumnNode (M:=M) ω δ Q T p :=
    ⟨fun ⟨p₀,tag,node⟩ => (kpair_injective_l M tag rp).2 ▸ node,fun h => ⟨p,rp,h⟩⟩
  exact (wd_budget_other_l Z hX ld rank' cert other rv notTagged).trans
    ((hd r).trans ((and_iff_right rR).trans exactTag))

#print axioms steel_closed_reflecting_pool
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
