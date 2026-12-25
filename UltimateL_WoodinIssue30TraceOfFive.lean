import UltimateL_WoodinIssue30OriginalTrace
/-!
# Neither ω nor the position is a new matching assumption

The parameter β is recovered using the no-new-ordinals theorem for
the original extension. No bound on the rank of the tree is needed.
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

include hw L orig ground zd old in
theorem ground_position :
    d.map (m.bound 0) = j.map w ∧
    ∃ β, M.IsOrdinal β ∧ d.map (m.bound 8) = j.map β := by
  have zt := preserves_zf_l (Levy.poset Z L) Z orig
  have kt := ZF.modelsKP zt
  obtain ⟨_,real,_,_,_,choice⟩ := (fromLeft_sat_l ψ zd m).mp old
  have om := (image_omega_kp_l d.map d.inj d.full zd kt real.1).eq_l zt.1
    (image_omega_kp_l j.map j.inj j.full Z kt hw)
  obtain ⟨_,_,_,_,_,_,_,_,_,od,_⟩ := choice
  have ord := image_ordinal_l d.map d.inj d.full zd.1 (fun _ => KP.mem_minimal_exists_d kt) od
  obtain ⟨β,ob,eq⟩ := every_ordinal_old Z (Levy.poset Z L) orig j ground ord
  exact ⟨om,β,ob,eq.symm⟩

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
theorem trace_of_five {R : M.Domain} (baire : Baire_d I w R) :
    ∃ β δ Y, M.IsOrdinal β ∧ d.map (m.bound 8) = j.map β ∧
      M.IsOrdinal δ ∧ (δ = β ∨ M.mem δ β) ∧
      Issue30Psi Z σ target p s x f g δ Y ∧ M.MemberSubset Y R ∧
      RankMarker.GhFixedGoal (M:=M) x f g Y R ∧
      Issue30Exact (issue30VirtualReadSchema ψ) (issue30Args p s x f g) w Y ∧
      ∀ y, Fn0_d (M:=M) w w y → (M.mem y Y ↔ T.mem (j.map y) (d.map (m.bound 9))) := by
  obtain ⟨omega,β,ob,pos⟩ := ground_position C hw ψ L orig j ground zd d m old
  obtain ⟨δ,Y,all⟩ := original_trace C hw lim wl cof ψ L orig j.map ground
    s p x f g β zd d m old origR omega tree cond px pf pg pos baire
  exact ⟨β,δ,Y,ob,pos,all⟩

#print axioms ground_position
#print axioms trace_of_five
end UltimateL.Intro.WeakCollapse.Steel66
