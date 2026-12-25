import UltimateL_WoodinIssue30ReadOriginal
/-!
# Steel 6.6, the ground trace (★) for the given successful set

The ground returns one B at one position δ ≤ β. All of its real bits
are computed against the same success in the original D, for the same
full collapse H. Nothing here selects an original D or a star tree.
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
  (j : M.Domain → T.Domain) (ground : ∀ z, Gval_d M B S B H z (j z))
  (s p x f g β : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (omega : d.map (m.bound 0) = j w) (tree : d.map (m.bound 2) = j s)
  (cond : d.map (m.bound 4) = j p) (px : d.map (m.bound 5) = j x)
  (pf : d.map (m.bound 6) = j f) (pg : d.map (m.bound 7) = j g)
  (pos : d.map (m.bound 8) = j β)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

include hw lim wl cof L orig ground zd old origR omega tree cond px pf pg pos in
set_option maxHeartbeats 2900000 in
theorem original_trace {R : M.Domain} (baire : Baire_d I w R) :
    ∃ δ Y, M.IsOrdinal δ ∧ (δ = β ∨ M.mem δ β) ∧
      Issue30Psi Z σ target p s x f g δ Y ∧ M.MemberSubset Y R ∧
      RankMarker.GhFixedGoal (M:=M) x f g Y R ∧
      Issue30Exact (issue30VirtualReadSchema ψ) (issue30Args p s x f g) w Y ∧
      ∀ y, Fn0_d (M:=M) w w y → (M.mem y Y ↔ T.mem (j y) (d.map (m.bound 9))) := by
  let a : M.Domain → Packet M := fun y => ⟨s,p,x,f,g,β,y⟩
  have one : ∀ y, Fn0_d (M:=M) w w y → (a y).issued Z ψ ∧
      ((a y).read Z ψ ↔ T.mem (j y) (d.map (m.bound 9))) := by
    intro y real
    apply read_original C hw lim wl cof ψ L orig j ground _ origR (a y) real zd d m old
    exact Fin.cases omega (Fin.cases tree (Fin.cases rfl (Fin.cases cond (Fin.cases px
      (Fin.cases pf (Fin.cases pg (Fin.cases pos (fun i => i.elim0))))))))
  obtain ⟨c,rc,_⟩ := fn0_identity_l k w
  obtain ⟨δ,Y,od,le,win⟩ := (one c rc).1
  obtain ⟨sub,good⟩ := (issue30_psi_identified Z σ target win win).2.2 _ _ baire
  refine ⟨δ,Y,od,le,win,sub,good,(issue30_fixed_read Z σ target baire win).1,?_⟩
  intro y real
  apply Iff.trans _ (one y real).2
  exact ⟨fun hit => ⟨δ,Y,win,hit⟩,fun ⟨_,_,test,hit⟩ =>
    (issue30_psi_identified Z σ target test win).2.1 ▸ hit⟩

#print axioms original_trace
end UltimateL.Intro.WeakCollapse.Steel66
