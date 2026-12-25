import UltimateL_WoodinIssue30IntermediateQuotient
/-!
# The entire exact bounded filter is evaluated in a later tower slice

This is the capture step immediately after the equality of reals in
the proof of Steel 6.6(c). Both the ordinal and the actual ordinary
condition set are preserved.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t

local_alias "Fᵤ" => s.slice hw q t u ut
local_alias "κ₀" => s.localHeight hw q t u ut


def HasPrefix (α P : D.left.Domain) (H : M.Domain) : Prop :=
  ∃ (a A B S : Lₜ.Domain), eₜ.map a = α ∧ eₜ.map B = P ∧ Lₜ.mem a κ₀ ∧
    Lₜ.mem B (s.localLevel hw q t u ut) ∧
    ∃ lev : Levy zₜ nₜ a A B S, ∃ gen : Generic_d Lₜ B S B (fun p => M.mem p.val H),
      ∃ (τ : Lₜ.Domain) (Y : Fᵤ.ext.Domain), Name_d Lₜ Qᵤ τ ∧
        Qval_d Lₜ Qᵤ Fᵤ.order Qᵤ Gᵤ τ Y ∧ Fᵤ.ext.MemberSubset Y (Fᵤ.j.map B) ∧
        (∀ p : Lₜ.Domain, Fᵤ.ext.mem (Fᵤ.j.map p) Y ↔ M.mem p.val H) ∧
        Fᵤ.Factors (Levy.poset zₜ lev) gen

theorem in_slice {α P : D.left.Domain} {H : M.Domain}
    (below : D.left.mem α u.height)
    (pref : s.Prefix α P H) (tab : Table D.groundMap P (s.lowFilter u) H) :
    s.HasPrefix hw q t u ut α P H := by
  obtain ⟨a,A,B,S,rfl,rfl,lev,gen⟩ := s.open_prefix hw q t u ut pref below
  have bound := levy_bound (s.level_zfc hw q t) Fᵤ.low Fᵤ.limit Fᵤ.rank
    (show Lₜ.mem a κ₀ from below) lev
  obtain ⟨Y,sub,read⟩ := (s.interpret_table hw q t u ut B H pref.2.1).mp tab
  obtain ⟨τ,name,value⟩ := value_name_l Y
  exact ⟨a,A,B,S,rfl,rfl,below,bound,lev,gen,τ,Y,name,value,sub,read,
    Fᵤ.factors (Levy.poset zₜ lev) gen (s.tower_size hw q t u ut).2.1 sub read⟩

theorem FullMatch.prefix_capture {s : SmallFactor D Λ V b R ψ}
    {Q : D.right.Domain} {A B S : D.left.Domain} {G : M.Domain}
    (m : s.FullMatch Q A B S G) (hw : M.IsOmega w) (q : OnStages Φ)
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m)
    {α : D.left.Domain} (al : D.left.mem α s.stages.l) :
    ∃ P H, s.Front α P H ∧ (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧
      ∃ r : s.stages.Stage, D.left.mem α r.height ∧
        ∀ u : s.stages.Stage, D.left.mem r.height u.height →
          ∀ (t : s.stages.Stage) (ut : D.left.mem u.height t.height),
            s.HasPrefix hw q t u ut α P H := by
  obtain ⟨P,H,front,cut⟩ := m.all_prefixes hw q act al
  obtain ⟨v,read⟩ := front.2
  obtain ⟨r,ar,vr⟩ := s.above_two al v.below
  refine ⟨P,H,front,cut,r,ar,?_⟩
  intro u ru t ut
  have o := v_ordinal_l (kp_pair_l s.native) u.rank
  exact s.in_slice hw q t u ut (o.transitive _ ru _ ar) front.1
    (s.raise_table q v u (o.transitive _ ru _ vr) read)

end SmallFactor
#print axioms SmallFactor.in_slice
#print axioms SmallFactor.FullMatch.prefix_capture
end UltimateL.Intro.WeakCollapse.Steel66
