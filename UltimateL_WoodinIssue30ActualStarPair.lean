import UltimateL_WoodinIssue30StarReading
/-!
# The true <Λ-complementing pair for the whole original R*-trace

In particular, no tree, uniformization, names for new queries,
or separate pointwise comparison is an input.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))
  (s p x f g : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (tree : d.map (m.bound 2) = j.map s)
  (cond : d.map (m.bound 4) = j.map p) (px : d.map (m.bound 5) = j.map x)
  (pf : d.map (m.bound 6) = j.map f) (pg : d.map (m.bound 7) = j.map g)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

local_alias "χ" => issue30VirtualReadSchema ψ
local_alias "row₅" => issue30Args p s x f g




local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
local_alias "J" => kp_pair_l (ZF.modelsKP zT)
local_alias "E" => d.map (m.bound 9)
local_alias "Rstar" => d.map (m.bound 3)

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2800000 in
theorem actual_star_pair {R : M.Domain} (baire : Baire_d I w R) :
    ∃ β ε Y, M.IsOrdinal β ∧ d.map (m.bound 8) = j.map β ∧
      M.IsOrdinal ε ∧ (ε = β ∨ M.mem ε β) ∧
      Issue30Psi Z σ target p s x f g ε Y ∧ M.MemberSubset Y R ∧
      RankMarker.GhFixedGoal (M:=M) x f g Y R ∧ Issue30Exact χ row₅ w Y ∧
      (∀ y, Fn0_d (M:=M) w w y → (M.mem y Y ↔ T.mem (j.map y) (d.map (m.bound 9)))) ∧
      ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R Y Ω Q K V W ∧
        (∀ P U, M.CardinalLess I P Λ → Cond_order_d M P U P →
          QComplements (M:=M) P U w Q K V W) ∧
        ∀ y, (T.mem y E ↔ StandardRStar Z w Λ B S H y ∧
            Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map K) (j.map V) y) ∧
          (T.mem y Rstar ∧ ¬ T.mem y E ↔ StandardRStar Z w Λ B S H y ∧
            Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map K) (j.map W) y) := by
  obtain ⟨β,ε,Y,ob,pos,oe,le,hit,sub,goal,ex,points,Ω,Q,K,V,W,oo,pair,all⟩ :=
    actual_pair_of_five C hw lim wl cof ψ L orig j ground s p x f g zd d m old
      origR tree cond px pf pg baire
  exact ⟨β,ε,Y,ob,pos,oe,le,hit,sub,goal,ex,points,Ω,Q,K,V,W,oo,pair,all,
    rstar_reading C hw lim wl cof ψ L orig j ground s p x f g zd d m old
      origR tree cond px pf pg pair ex all⟩

#print axioms actual_star_pair
end UltimateL.Intro.WeakCollapse.Steel66
