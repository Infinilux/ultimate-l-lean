import UltimateL_WoodinGHMoveTrace
import UltimateL_WoodinGHMoveLocal

/-! Rigidity across carriers: equal rank domains already suffice.
Neither mutual containment nor equality of the assignment spaces is used. -/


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

variable {e c' m' x' α' β' X' E' a' s' t' p' z' : M.Domain}

include hw in
set_option maxHeartbeats 2100000 in
theorem gh_move_unique (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (first : GhCutFrame Z B w q x α X D) (second : GhCutFrame Z C w q y β X E) : y = x := by
  obtain ⟨z,p,t,e,a,s,wb,_,xb,sb,h,k,code,seq,zero,ex,space,loc,uniq⟩ :=
    gh_move_trace Z tb rb first
  obtain ⟨z',p',t',c,b,v,wc,yc,xc,_,h',k',code',seq',zero',_,space',loc',_⟩ :=
    gh_move_trace Z tc rc second
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z k k'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z h h'
  obtain rfl := sc_num_injective_l J Z hw code code'
  obtain rfl := oc_seq_injective_l J Z hw seq seq'
  obtain rfl := Z.1.eq_of_same_members e c fun i => iff_of_false (zero i) (zero' i)
  have yes := gh_move_local Z hw tb rb wb xb sb zero ex
    (gh_move_stable Z tb rb wb xb space) (gh_move_stable Z tc rc wc xc space')
    loc loc' (fun u ub => (space.2 u ub).mpr)
  apply uniq y _ yes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yx,_⟩ := yes
  exact tb X xb y yx

#print axioms gh_move_unique
end UltimateL.Intro.RankMarker
