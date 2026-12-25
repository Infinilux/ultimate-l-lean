import UltimateL_WoodinIssue30WholeInterval
/-!
# Return the absorbed filter to the actual ambient model and recover tables

The upper tower is one of the original projections. Its filter exists
as an actual set by intersection with G. This is the parameter needed
to bring the new prefix back from the upper extension.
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

include ut in
theorem filter_set :
    ∃ H, ∀ x, M.mem x H ↔ ∃ p : Lₜ.Domain, Gᵤ p ∧ p.val = x := by
  obtain ⟨H,h⟩ := KP.intersection_exists_d k s.G u.Q.val
  refine ⟨H,?_⟩
  intro x
  apply (h x).trans
  constructor
  · rintro ⟨gx,hx⟩
    exact ⟨⟨x,s.transitive_level t _ (s.nested q t u ut).2 _ hx⟩,⟨gx,hx⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact hp

theorem trace_filter {A : Lₜ.Domain} {g : Lₜ.Domain → Prop}
    (proper : ∀ p, g p → Lₜ.mem p A) (live : Realized Fᵤ.j g) :
    ∃ H, M.MemberSubset H A.val ∧ Table D.groundMap (eₜ.map A) (s.lowFilter u) H ∧
      ∀ p : Lₜ.Domain, g p ↔ M.mem p.val H := by
  obtain ⟨K,hit⟩ := live
  have ks : Fᵤ.ext.MemberSubset K (Fᵤ.j.map A) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (hit x).mp hx
    exact Fᵤ.j.mem.mpr (proper p hp)
  obtain ⟨_,front⟩ := s.filter_set hw q t u ut
  let e := s.ambient hw q t
  obtain ⟨H,sub,read⟩ := ct_subsets_lift_l zₜ Z Fᵤ.po Fᵤ.generic Fᵤ.j.map Fᵤ.ground
    e.map e.inj e.full front ks
  refine ⟨H,sub,(s.interpret_table hw q t u ut A H sub).mpr ⟨K,ks,fun p => (read p).symm⟩,?_⟩
  intro p
  rw [show M.mem p.val H ↔ Fᵤ.ext.mem (Fᵤ.j.map p) K from read p,hit]
  exact ⟨fun h => ⟨p,h,rfl⟩,fun ⟨a,h,eq⟩ => Fᵤ.j.inj eq ▸ h⟩

theorem import_tables {A R : Lₜ.Domain} {H : M.Domain}
    (sub : M.MemberSubset H A.val)
    (O : Cond_order_d Lₜ A R A)
    (gen : Generic_d Lₜ A R A (fun p => M.mem p.val H))
    (f : FullMap Fᵤ.ext (extension_l Lₜ zₜ A R A (fun p => M.mem p.val H)))
    (gr : ∀ a, Gval_d Lₜ A R A (fun p => M.mem p.val H) a (f.map (Fᵤ.j.map a)))
    {B : Lₜ.Domain} {x : M.Domain} (xs : M.MemberSubset x B.val)
    (read : Table D.groundMap (eₜ.map B) (s.lowFilter u) x) :
    Table D.groundMap (eₜ.map B) (fun p => M.mem p.val H) x := by
  obtain ⟨y,ys,yr⟩ := (s.interpret_table hw q t u ut B x xs).mp read
  have cut := Table.restrict (e:=D.groundMap) (i:=s.ambient hw q t)
    (s.level_zfc hw q t) s.native (s.level_rich hw q t) (fun _ => rfl)
    (G:=fun p => M.mem p.val H) B A (fun _ h => sub _ h) x
  apply cut.mpr
  apply (Table.subvalue zₜ _ (s.ambient hw q t) O gen B x xs).mpr
  exact ⟨Fᵤ.j.composed f,f.map y,gr,(image_subset_iff_l f.map f.inj f.full).mpr ys,
    fun d => f.mem.trans (yr d)⟩

end SmallFactor
#print axioms SmallFactor.trace_filter
#print axioms SmallFactor.import_tables
end UltimateL.Intro.WeakCollapse.Steel66
