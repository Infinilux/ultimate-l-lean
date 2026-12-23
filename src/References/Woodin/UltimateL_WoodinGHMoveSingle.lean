import UltimateL_WoodinGHMoveSigma

/-! Only local functionality for hereditarily countable witnesses
at countable indices is needed. No totality or correctness on other
indices is assumed. -/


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
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (real : Baire_d J w R)

local_alias "Out" => ghMovePat (.existsE ψ) cl
variable (oq : M.IsOrdinal q) (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w)
    (dq : M.MemberSubset δ q) (xr : M.mem x R)

def GhMoveSingle (w R δ q : M.Domain) : Prop :=
  ∀ r, M.IsOrdinal r → M.MemberSubset δ r → M.MemberSubset r q →
    M.CardinalLessOrEqual J r w → ∀ x, M.mem x R → ∀ y, M.mem y R →
      (∃ t, Kh_counted_d w t ∧ Pat.denote (ja_env_l r) x t) →
      (∃ t, Kh_counted_d w t ∧ Pat.denote (ja_env_l r) y t) → x = y

include dl real in
theorem gh_move_digit (ex : ∃ t, Pat.denote (ja_env_l r) x t)
    (rx : M.mem x R) (px : M.mem p x) : ∃ B, Out.denote (ja_env_l r) p B := by
  obtain ⟨t,hit⟩ := ex
  obtainₛ L,one := ⟪{r,x}⟫
  obtainₛ H,two := ⟪{t,w}⟫
  obtainₛ P,join := ⟪L ∪ H⟫
  obtain ⟨B,tb,pb,_⟩ := ZF.tc_exists_l J Z P
  have left (a) (al : M.mem a L) := tb P pb a ((join a).mpr (.inl al))
  have right (a) (ah : M.mem a H) := tb P pb a ((join a).mpr (.inr ah))
  have point := (gh_move_sigma_read ψ cl dl tb (left r ((one r).mpr (.inl rfl)))
    (left x ((one x).mpr (.inr rfl)))).mpr ⟨t,right t ((two t).mpr (.inl rfl)),hit⟩
  exact ⟨B,(gh_move_matrix_read Z real.1 (.existsE ψ) cl real).mpr
    ⟨tb,right w ((two w).mpr (.inr rfl)),x,rx,px,point⟩⟩

include dl real dc oq od sd dq xr in
set_option maxHeartbeats 2200000 in
theorem gh_move_graph (ex : ∃ t, Pat.denote (ja_env_l q) x t)
    (single : GhMoveSingle Z ψ cl w R δ q) :
    ∃ r, M.IsOrdinal r ∧ M.MemberSubset δ r ∧ M.MemberSubset r q ∧
      M.CardinalLessOrEqual J r w ∧ (∃ u, Kh_counted_d w u ∧ Pat.denote (ja_env_l r) x u) ∧
      GhEntryGraph (M:=M) Out r x := by
  have small := (gh_counted_omega_reals Z real.1).2
  obtain ⟨r,ord,dr,rq,sr,u,uh,yes⟩ := gh_move_sigma Z real.1 dc ψ cl dl
    (small x (fn0_of_function_l K ((real.2 x).mp xr))) oq ex od sd dq
  refine ⟨r,ord,dr,rq,sr,⟨u,uh,yes⟩,fun p => ?_⟩
  constructor
  · exact gh_move_digit Z ψ cl dl real ⟨u,yes⟩ xr
  rintro ⟨B,hit⟩
  obtain ⟨tb,wb,y,yr,py,point⟩ := (gh_move_matrix_read Z real.1 (.existsE ψ) cl real).mp hit
  obtain ⟨rb,yb,sat⟩ := point
  have candidate := (gh_move_sigma_read ψ cl dl tb rb yb).mp
    ⟨rb,yb,sat⟩
  have rh := gh_counted_subset Z real.1 ord.transitive sr (show M.MemberSubset r r from fun _ => id)
  obtain ⟨v,vh,ok⟩ := gh_hull_reflect Z real.1 dc ψ cl dl
    (small y (fn0_of_function_l K ((real.2 y).mp yr))) rh
    (by obtain ⟨t,_,read⟩ := candidate; exact ⟨t,read⟩)
  obtain rfl := single r ord dr rq sr x xr y yr ⟨u,uh,yes⟩ ⟨v,vh,ok⟩
  exact py

#print axioms gh_move_digit
#print axioms gh_move_graph
end UltimateL.Intro.RankMarker
