import UltimateL_RQClosedRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjection

/-! # Soundness of weak presentations with a variable witness relation

At each forcing budget we allow a different set B of paired reals.
Project the measured tree before taking the rank complement. This avoids
any assumption that arbitrary UB sets are closed under projection.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The first coordinate projection of B, coded by the digit pairing J. -/
def RealProjection (Z : M.Models ZF) (R J B A : M.Domain) : Prop :=
  ∀ x, M.mem x R → (M.mem x A ↔ ∃ y r, M.mem y R ∧ M.mem r B ∧
    Rp_d (kp_pair_l (ZF.modelsKP Z)) J x y r)

/-- Project after intersecting B with the body of a tree of words. -/
def ClosedProjection (Z : M.Models ZF) (w R J B A : M.Domain) : Prop :=
  ∃ W L D, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w W ∧ M.MemberSubset L W ∧
    M.MemberSubset D R ∧ (∀ x, M.mem x R → (M.mem x D ↔ Branch_d W L x ∧ M.mem x B)) ∧
    RealProjection Z R J D A

/-- A weakly homogeneous presentation suffices to construct a pair of
complementary trees for every poset of the model. -/
theorem treeBaire_of_closed_projections (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w R A : M.Domain} (real : Baire_d I w R)
    (weak : ∀ κ, M.IsOrdinal κ → M.mem w κ →
      ∃ J B, Npair_d I w J ∧ ClosedProjection Z w R J B A ∧ Represents (M := M) w R B κ) :
    TreeBaire Z w R A := by
  intro P O ord
  obtain ⟨W, S_B, W_B, μ, κ, pow, names, power, _, card, wκ, μκ, size, bound⟩ :=
    exists_rq_kappa_budget C (B := P) real.1
  obtain ⟨J,B,digits,⟨K₀,L₀,B₀,ks,_,_,keep,pr⟩,rep⟩ := weak κ card.1 wκ
  let d := rep.toRQNodeData
  obtain ⟨Q,F,T,U,pair,words,tree,small,rows,_,measured,proj₀⟩ :=
    d.measured_tree C real.1 real card.1 wκ
  have pool := rows.toCompletePool Z d card.1
  obtain ⟨T₀,tr₀,cut⟩ := restrict_measured_tree C (L := L₀) real.1 pair ks words tree
    (fun x fx => (proj₀ x fx).trans (measured x fx))
  have proj x (fx : Fn0_d w w x) : Tp_projection_d I w w Q F T₀ x ↔ M.mem x B₀ :=
    (cut x fx).1.trans ((and_congr Iff.rfl (proj₀ x fx)).trans
      (keep x ((real.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx))).symm)
  obtain ⟨_,X,V,f,H,S,U',letters,ws,pull,tr,sc,closed,truth⟩ :=
    rq_real_projection_l Z C real.1 pair digits words tr₀ small pool (fun x fx => (cut x fx).2)
  have projected (x : M.Domain) (fx : Fn0_d w w x) :
      Tp_projection_d I w w V H S x ↔ M.mem x A := by
    have xx := fn0_function_l (ZF.modelsKP Z) fx
    rw [letters.projection_l Z real.1 words ws pull fx,pr x ((real.2 x).mpr xx)]
    constructor
    · rintro ⟨y,r,fy,xy,hr⟩
      have yy := fn0_function_l (ZF.modelsKP Z) fy
      have fr := fn0_of_function_l (ZF.modelsKP Z) (rp_type_l I Z digits xx yy xy)
      exact ⟨y,r,(real.2 y).mpr yy,(proj r fr).mp hr,xy⟩
    · rintro ⟨y,r,hy,hr,xy⟩
      have yy := (real.2 y).mp hy
      have fr := fn0_of_function_l (ZF.modelsKP Z) (rp_type_l I Z digits xx yy xy)
      exact ⟨y,r,fn0_of_function_l (ZF.modelsKP Z) yy,xy,(proj r fr).mpr hr⟩
  have acc x fx := (projected x fx).symm.trans (truth x fx)
  obtain ⟨L,e,θ,D,K,Λ,Y,F',seq,idx,budget,charts,oΛ,py,wy,build⟩ :=
    rq_measured_complements_l Z C real.1 sc pow size card.1 μκ wκ closed
  obtain ⟨T',tree',nodes,neg⟩ := build V S
  let gc : RQGroundComplement Z w R A κ X U' V H S :=
    ⟨L,e,θ,D,K,Λ,Y,F',T',seq,idx,budget,charts,oΛ,py,wy,tree',nodes,projected,
      fun x fx => (neg x fx).trans (not_congr (acc x fx).symm)⟩
  exact rq_ground_pair_forcing C count ord real card.1 wκ μκ names power bound sc
    closed gc letters.new ws tr acc

end UltimateL.Sealing.Measure
