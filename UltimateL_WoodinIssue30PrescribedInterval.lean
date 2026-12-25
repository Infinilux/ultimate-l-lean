import UltimateL_WoodinIssue30PrescribeTail
/-!
# A prescribed long condition whose initial restriction has already been accepted

No generic meeting just an unrelated dense set suffices. This construction
chooses the particular tail component of the requested condition.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace TowerView
variable {Q : M.Domain} {g₀ g₁ : M.Domain → Prop}
    (u : TowerView C w δ V P g₀) (v : TowerView C w ε W Q g₁)
    (uv : M.mem δ ε) (cut : ∀ p, g₀ p ↔ g₁ p ∧ M.mem p P)


open OrdinaryTailProof
variable {α Ka Pa Ua Kb Pb Ub : M.Domain} {h : M.Domain → Prop}

include uv cut in
theorem prescribed_interval (base : Levy Z w α Ka Pa Ua) (high : Levy Z w δ Kb Pb Ub)
    (gen : Generic_d M Pa Ua Pa h) (ad : M.mem α δ)
    {H : u.ext.Domain} (sub : u.ext.MemberSubset H (u.j.map Pa))
    (read : ∀ p, h p ↔ u.ext.mem (u.j.map p) H)
    {q r : M.Domain} (hq : h q) (hr : M.mem r Pb)
    (match' : ∀ p, M.mem p Pa → M.MemberSubset p r → M.MemberSubset p q) :
    ∃ G : M.Domain → Prop, Realized v.j G ∧ Generic_d M Pb Ub Pb G ∧
      (∀ p, h p ↔ M.mem p Pa ∧ G p) ∧ G r := by
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists C Ka Pb
  obtain ⟨a,t,ha,ht,join⟩ := ordinary_split C base high tail (u.limit.1.mem ad) hr
  have aq := match' a ha (fun x hx => (join x).mpr (.inl hx))
  have ga := gen.upward _ _ hq ha ((base.order _ _).mpr ⟨(gen.proper _ hq).1,ha,aq⟩)
  have low := levy_bound C v.low v.limit v.rank (v.limit.1.transitive _ uv _ ad) base
  have bound := levy_bound C v.low v.limit v.rank uv high
  have bv := v_subset_mem_l I v.rank bound (fun x hx => ((tail.conditions x).mp hx).1)
  obtain ⟨front,j,g,jg,gt,back,gg⟩ := u.prescribe v cut sub read low (Levy.poset Z base) gen
    bv (tail.poset C) ht
  obtain ⟨G,live,gen',same,accept,_⟩ := realized_join_at (C:=C) base high gen j (ZFC.models_zf_l v.zfc)
    u.omega (u.limit.1.mem ad) (u.limit.1.transitive α ad) jg tail gg front back
  exact ⟨G,live,gen',same,accept a t r ga gt join⟩

end TowerView
#print axioms TowerView.prescribed_interval
end UltimateL.Intro.WeakCollapse.Steel66
