import UltimateL_WoodinSteelAccessibleRankCopy
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Definitional.Project.Predicate

/-! # Collection at the wellfounded part of a native ZF model

For any definable relation on a set of inputs, if there is a
wellfounded output at every input then there is a single *wellfounded*
rank collecting such outputs. This does not assert external
wellfoundedness of the native model, regularity of an external ordinal,
or choice inside that model. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- An actual native rank is accessible exactly when the set is. -/
theorem steel_rank_acc_iff (Z : M.Models ZF) {x α : M.Domain}
    (rank : Rk_d (kp_pair_l (ZF.modelsKP Z)) x α) : Acc M.mem x ↔ Acc M.mem α := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  constructor
  · intro hx
    induction hx generalizing α with
    | intro x _ ih =>
      refine .intro α (fun β βα => ?_)
      apply Classical.byContradiction
      intro bad
      have oβ := (rank.ordinal I).mem βα
      obtain ⟨U,rU⟩ := ZF.v_exists_l I Z oβ
      have sub : M.MemberSubset x U := by
        intro y hy
        obtain ⟨δ,ry⟩ := ZF.rk_exists_l I Z y
        have ok := ih y hy ry
        rcases KP.ordinal_trichotomy_l k (ry.ordinal I) oβ with e | lt | gt
        · exact False.elim (bad (e ▸ ok))
        · exact (ZF.rk_mem_l I Z ry rU).mpr lt
        · exact False.elim (bad (ok.inv gt))
      obtain ⟨_,_,_,min⟩ := rank
      exact KP.mem_irrefl_d k β (min β U rU sub β βα)
  · intro hα
    induction hα generalizing x with
    | intro α _ ih =>
      refine .intro x (fun y hy => ?_)
      obtain ⟨δ,ry⟩ := ZF.rk_exists_l I Z y
      exact ih δ (ZF.rk_member_l I Z ry rank hy) ry

private noncomputable def collectRank {n} (φ : BinarySchema n) : UnarySchema (n+1) := {
  code := closedₛ .existsE (.conj (v_m kpair_convention_l (.bound 1) .newest)
    (Formula.forallMem (.bound 2) (Formula.existsMem (.bound 1)
      (binary_pred_m φ (fun i => .bound i.succ.succ.succ.succ.succ) (.bound 1) .newest)))) }

private theorem collectRank_read (Z : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n) (a β : M.Domain) :
    (collectRank φ).denote (ρ.push a) β ↔ ∃ U, V_d (kp_pair_l (ZF.modelsKP Z)) β U ∧
      ∀ x, M.mem x a → ∃ y, M.mem y U ∧ φ.denote ρ x y := by
  simp only [collectRank,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,v_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1,binary_pred_sat_l]
  rfl

/-- No least illfounded ordinal: minimize the definable ordinal bound
on all outputs. Every illfounded height bounds every wellfounded set,
so the least such height must be wellfounded. -/
theorem steel_collect_accessible_outputs (Z : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n)
    (a : M.Domain) (total : ∀ x, M.mem x a → ∃ y, Acc M.mem y ∧ φ.denote ρ x y) :
    ∃ β U, M.IsOrdinal β ∧ Acc M.mem β ∧ V_d (kp_pair_l (ZF.modelsKP Z)) β U ∧
      ∀ x, M.mem x a → ∃ y, M.mem y U ∧ φ.denote ρ x y := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have outside (b : M.Domain) (ob : M.IsOrdinal b) (bad : ¬ Acc M.mem b) :
      (collectRank φ).denote (ρ.push a) b := by
    obtain ⟨V,rV⟩ := ZF.v_exists_l I Z ob
    refine (collectRank_read Z φ ρ a b).mpr ⟨V,rV,fun x hx => ?_⟩
    obtain ⟨y,ay,ok⟩ := total x hx
    obtain ⟨r,hr⟩ := ZF.rk_exists_l I Z y
    have ar := (steel_rank_acc_iff Z hr).mp ay
    refine ⟨y,(ZF.rk_mem_l I Z hr rV).mpr ?_,ok⟩
    rcases KP.ordinal_trichotomy_l k (hr.ordinal I) ob with eq | rb | br
    · exact False.elim (bad (eq ▸ ar))
    · exact rb
    · exact False.elim (bad (ar.inv br))
  by_cases h : ∀ b : M.Domain, M.IsOrdinal b → Acc M.mem b
  · obtain ⟨B,collection⟩ := ZF.collection_exists_d Z φ ρ a (fun x hx =>
      (total x hx).imp fun _ v => v.2)
    obtain ⟨β,V,rV,bV⟩ := ZF.v_cover_l I Z B
    exact ⟨β,V,v_ordinal_l I rV,h β (v_ordinal_l I rV),rV,fun x hx =>
      (collection x hx).imp (fun y hy => ⟨v_transitive_l I rV B bV y hy.1,hy.2⟩)⟩
  · obtain ⟨b,ob,bad⟩ : ∃ b : M.Domain, M.IsOrdinal b ∧ ¬ Acc M.mem b := by
      apply Classical.byContradiction
      intro no
      exact h (fun b ob => Classical.byContradiction (fun bad => no ⟨b,ob,bad⟩))
    obtain ⟨β,oβ,good,least⟩ := ZF.ordinal_min_l Z (collectRank φ) (ρ.push a) ob (outside b ob bad)
    have aβ : Acc M.mem β := .intro β fun γ γβ => Classical.byContradiction fun notAcc =>
      least γ γβ (outside γ (oβ.mem γβ) notAcc)
    obtain ⟨U,rU,coll⟩ := (collectRank_read Z φ ρ a β).mp good
    exact ⟨β,U,oβ,aβ,rU,coll⟩

#print axioms steel_rank_acc_iff
#print axioms steel_collect_accessible_outputs
end UltimateL.Intro.WeakCollapse
