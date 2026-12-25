import UltimateL_WoodinIssue30ReturnFive
/-!
# A single bounded ordinal alphabet, after return

Narrow inside the target, not in the forcing extension and not in the
larger universe. Both new trees literally use one alphabet and word space.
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

open RankMarker Pmax

section
variable {N : Structure.{0}} (zn : N.Models ZF)
local_alias "A" => kp_pair_l (ZF.modelsKP zn)

def CommonSmallPair (v R θ X : N.Domain) : Prop :=
  N.MemberSubset X R ∧ ∃ α Q F U V,
    N.mem α θ ∧ N.IsOrdinal α ∧ N.IsCartesianProduct A Q v α ∧
    Fseq_space_d A v Q F ∧ Tree_d (M:=N) F U ∧ Tree_d (M:=N) F V ∧
    ∀ y, N.mem y R → (Tp_projection_d A v v Q F U y ↔ N.mem y X) ∧
      (Tp_projection_d A v v Q F V y ↔ ¬ N.mem y X)

theorem common_small {v R θ X : N.Domain} (real : Baire_d A v R) (th : Theta A R θ)
    (two : GhTwoSuslin zn v R X) : CommonSmallPair zn v R θ X := by
  obtain ⟨sub,Y,a,b,comp,oa,ta,ob,tb⟩ := two
  obtain ⟨α,at₀,pos⟩ := gh_small_suslin_projection zn real th oa ta
  obtain ⟨β,bt,neg⟩ := gh_small_suslin_projection zn real th ob tb
  have both : ∃ μ, N.mem μ θ ∧ N.MemberSubset α μ ∧ N.MemberSubset β μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zn) (th.1.mem at₀) (th.1.mem bt) with eq|lt|gt
    · subst β
      exact ⟨α,at₀,fun _ => id,fun _ => id⟩
    · exact ⟨β,bt,(th.1.mem bt).transitive.memberSubset lt,fun _ => id⟩
    · exact ⟨α,at₀,fun _ => id,(th.1.mem at₀).transitive.memberSubset gt⟩
  obtain ⟨μ,mt,am,bm⟩ := both
  obtain ⟨Q,cart⟩ := ZF.exists_cartesianProduct zn A v μ
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l A zn real.1 Q
  have lift {ρ B : N.Domain} (inc : N.MemberSubset ρ μ) (p₀ : GhOrdinaryProjection zn v ρ B) :
      ∃ U, Tree_d (M:=N) F U ∧ ∀ y, N.mem y R → (Tp_projection_d A v v Q F U y ↔ N.mem y B) := by
    obtain ⟨q,l,t,c,fs,tr,ans⟩ := p₀
    obtain ⟨_,inj⟩ := ZF.exists_inclusionInjection zn A inc
    obtain ⟨_,ci⟩ := Measure.exists_coord_inj zn c cart inj
    obtain ⟨U,tu,_,same⟩ := Measure.recode_tree_of_inj zn real.1 ci fs words tr
    exact ⟨U,tu,fun y yr => (same y).trans (ans y (fn0_of_function_l (ZF.modelsKP zn) ((real.2 y).mp yr)))⟩
  obtain ⟨U,tu,pu⟩ := lift am pos
  obtain ⟨V,tv,pv⟩ := lift bm neg
  exact ⟨sub,μ,Q,F,U,V,mt,th.1.mem mt,cart,words,tu,tv,
    fun y yr => ⟨pu y yr,(pv y yr).trans ((comp y).trans (and_iff_right yr))⟩⟩

end

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2200000 in
theorem strict_return_of_five {N V : Structure.{0}} (zn : N.Models ZF) (zv : V.Models ZF)
    (h : FullMap M N) (i : FullMap T V) (r : FullMap N V)
    (square : ∀ a, i.map (j.map a) = r.map (h.map a))
    {R θ : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP zn)) (h.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP zn)) (h.map w))
    (th : Theta (kp_pair_l (ZF.modelsKP zn)) R θ)
    (align : i.map Rstar = r.map R) :
    ∃ Y, r.map Y = i.map E ∧ GhFixedGoal (M:=N) (h.map x) (h.map f) (h.map g) Y R ∧
      CommonSmallPair zn (h.map w) R θ Y := by
  obtain ⟨Y,eq,hit,two⟩ := returns_of_five C hw lim wl cof ψ L orig j ground
    s p x f g zd d m old origR tree cond px pf pg zn zv h i r square real dc align
  exact ⟨Y,eq,hit,common_small zn real th two⟩

#print axioms common_small
#print axioms strict_return_of_five
end UltimateL.Intro.WeakCollapse.Steel66
