import UltimateL_WoodinGHMoveConflict

/-! An existential bounded-matrix test on the real itself, with a
single ordinal parameter of arbitrary size. -/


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

include dl in
theorem gh_move_sigma_read (tb : M.TransitiveSet B) (rb : M.mem r B) (yb : M.mem y B) :
    GhMovePoint (M:=M) (.existsE ψ) B r y ↔ ∃ t, M.mem t B ∧ Pat.denote (ja_env_l r) y t := by
  let n : Nonempty {z // M.mem z B} := ⟨⟨y,yb⟩⟩
  let a : (rt_model_l B n).Domain := ⟨y,yb⟩
  let b : (rt_model_l B n).Domain := ⟨r,rb⟩
  let ρ : Env (rt_model_l B n) 2 := ⟨Fin.cases a (fun _ => b),fun _ => b⟩
  have read (t : (rt_model_l B n).Domain) :
      Formula.satisfies (ρ.push t) ψ ↔ Pat.denote (ja_env_l r) y t.val := by
    refine Iff.trans ?_ (gh_entry_absolute ψ cl dl tb n b a t)
    rw [BinarySchema.read_open]
    apply Formula.closed_env_l _ cl
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun z => z.elim0) l) j) i
  constructor
  · rintro ⟨_,_,yes⟩
    obtain ⟨t,ok⟩ := (Formula.satisfies_exists_iff ρ ψ).mp yes
    exact ⟨t.val,t.property,(read t).mp ok⟩
  rintro ⟨t,tb,ok⟩
  exact ⟨rb,yb,(Formula.satisfies_exists_iff ρ ψ).mpr ⟨⟨t,tb⟩,(read ⟨t,tb⟩).mpr ok⟩⟩

include Z hw dc dl in
theorem gh_move_sigma (xh : Kh_counted_d w x) (oq : M.IsOrdinal q)
    (ex : ∃ t, Pat.denote (ja_env_l q) x t)
    (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w) (dq : M.MemberSubset δ q) :
    ∃ r, M.IsOrdinal r ∧ M.MemberSubset δ r ∧ M.MemberSubset r q ∧
      M.CardinalLessOrEqual J r w ∧ ∃ u, Kh_counted_d w u ∧ Pat.denote (ja_env_l r) x u := by
  obtain ⟨t,read⟩ := ex
  obtainₛ L,one := ⟪{q,x}⟫
  obtainₛ H,two := ⟪{t,w}⟫
  obtainₛ P,join := ⟪L ∪ H⟫
  obtain ⟨T,tt,pt,_⟩ := ZF.tc_exists_l J Z P
  have left (a) (al : M.mem a L) := tt P pt a ((join a).mpr (.inl al))
  have right (a) (ah : M.mem a H) := tt P pt a ((join a).mpr (.inr ah))
  have point := (gh_move_sigma_read ψ cl dl tt (left q ((one q).mpr (.inl rfl)))
    (left x ((one x).mpr (.inr rfl)))).mpr ⟨t,right t ((two t).mpr (.inl rfl)),read⟩
  obtain ⟨_,B,_,r,h,_,xa,rb,_,ord,le,sr,dr,hit⟩ :=
    gh_move_point Z hw dc (.existsE ψ) cl tt (right w ((two w).mpr (.inr rfl))) xh oq point od sd dq
  obtain ⟨u,ub,ok⟩ := (gh_move_sigma_read ψ cl dl h.1 rb (h.2.2.1 x xa)).mp hit
  obtain ⟨f,fn,inj⟩ := h.2.1
  exact ⟨r,ord,dr,le,sr,u,⟨B,f,h.1,ub,fn0_of_function_l K fn,fun a _ b _ i _ => inj a b i⟩,ok⟩

#print axioms gh_move_sigma_read
#print axioms gh_move_sigma
end UltimateL.Intro.RankMarker
