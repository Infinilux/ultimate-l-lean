import UltimateL_WoodinGHHullRead
import UltimateL_WoodinGHHullDerivation

/-! The Lévy reflection argument for two hereditarily countable parameters.
An arbitrary ambient witness for a bounded matrix may be replaced by an HC witness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

include Z hw in
theorem gh_hull_support (ph : Kh_counted_d w p) (qh : Kh_counted_d w q) :
    ∃ A, M.TransitiveSet A ∧ M.CardinalLessOrEqual J A w ∧ M.mem p A ∧ M.mem q A := by
  obtain ⟨B,f,tb,pb,ff,fi⟩ := ph
  obtain ⟨D,g,td,qd,gf,gi⟩ := qh
  have bs : M.CardinalLessOrEqual J B w := ⟨f,fn0_function_l K ff,
    fun x y i a b => fi x (ff.bound_l a).1 y (ff.bound_l b).1 i (ff.bound_l a).2 a b⟩
  have ds : M.CardinalLessOrEqual J D w := ⟨g,fn0_function_l K gf,
    fun x y i a b => gi x (gf.bound_l a).1 y (gf.bound_l b).1 i (gf.bound_l a).2 a b⟩
  obtainₛ A,join := ⟪B ∪ D⟫
  refine ⟨A,?_,ZF.countable_union_two_l J Z hw bs ds join,
    (join p).mpr (.inl pb),(join q).mpr (.inr qd)⟩
  intro x xa y yx
  exact (join y).mpr (((join x).mp xa).imp (fun h => tb x h y yx) (fun h => td x h y yx))

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

include hw dc dl in
theorem gh_hull_reflect (ph : Kh_counted_d w p) (qh : Kh_counted_d w q)
    (ex : ∃ t, Pat.denote (ja_env_l q) p t) :
    ∃ t, Kh_counted_d w t ∧ Pat.denote (ja_env_l q) p t := by
  obtain ⟨A,ta,small,pa,qa⟩ := gh_hull_support Z hw ph qh
  obtain ⟨t,hit⟩ := ex
  obtainₛ D,ins := ⟪A ∪ {t}⟫
  obtain ⟨X,tx,dx,_⟩ := ZF.tc_exists_l J Z D
  have ax : M.MemberSubset A X := fun y h => tx D dx y ((ins y).mpr (.inl h))
  have xt := tx D dx t ((ins t).mpr (.inr rfl))
  obtain ⟨B,j,h⟩ := gh_hull_collapse Z hw dc tx ta ⟨p,pa⟩ ax small
  obtain ⟨v,vb,yes⟩ := gh_hull_entry Z hw ψ cl dl tx h ax pa qa ⟨t,xt,hit⟩
  obtain ⟨f,fn,inj⟩ := h.2.1
  exact ⟨v,⟨B,f,h.1,vb,fn0_of_function_l K fn,fun x _ y _ i _ => inj x y i⟩,yes⟩

include dl in
theorem gh_hull_cut_iff (real : Baire_d J w R) (dc : Dc_d J w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (seed : Seed (M:=M) D R S)
    (ju : Ja_d (M:=M) S κ U) (ph : Kh_counted_d w p) (qh : Kh_counted_d w q) :
    (∃ t, Pat.denote (ja_env_l q) p t) ↔
      ∃ t, M.mem t U ∧ Pat.denote (ja_env_l q) p t := by
  refine ⟨fun h => ?_,fun ⟨t,_,ok⟩ => ⟨t,ok⟩⟩
  obtain ⟨v,vh,ok⟩ := gh_hull_reflect Z real.1 dc ψ cl dl ph qh h
  exact ⟨v,gh_hc_cut Z real wk reg seed ju vh,ok⟩

#print axioms gh_hull_support
#print axioms gh_hull_reflect
#print axioms gh_hull_cut_iff
end UltimateL.Intro.RankMarker
