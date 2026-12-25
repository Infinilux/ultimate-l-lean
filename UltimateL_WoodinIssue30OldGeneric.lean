import UltimateL_WoodinIssue30Service
/-!
# Genericity over W as one predicate of the ambient model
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


set_predicate OldGeneric / oldGeneric_m (W P H) in M :=
  ⟪H ⊆ P ∧ (∃ p ∈ H, p = p) ∧
    (∀ p ∈ H, ∀ q ∈ P, q ⊆ p → q ∈ H) ∧
    (∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, p ⊆ r ∧ q ⊆ r) ∧
    (∀ p ∈ H, ∀ E ∈ W, DenseFrom(P,E,p) → ∃ r ∈ H, r ∈ E)⟫

namespace Collapses
variable (D : Collapses C w X Y Φ)

theorem native_subset (p q : D.left.Domain) :
    M.MemberSubset p.val q.val ↔ D.left.MemberSubset p q :=
  ⟨fun h x hx => h x.val hx,fun h x hx => h ⟨x,D.ground.trans _ p.property _ hx⟩ hx⟩

theorem native_dense (P E p : D.left.Domain) :
    DenseFrom P.val E.val p.val ↔ DenseFrom P E p := by
  constructor
  · intro h q hq pq
    obtain ⟨r,hr,qr,re⟩ := h q.val hq ((native_subset D _ _).mpr pq)
    let z : D.left.Domain := ⟨r,D.ground.trans _ P.property _ hr⟩
    exact ⟨z,hr,(native_subset D q z).mp qr,re⟩
  · intro h q hq pq
    let z : D.left.Domain := ⟨q,D.ground.trans _ P.property _ hq⟩
    obtain ⟨r,hr,qr,re⟩ := h z hq ((native_subset D p z).mp pq)
    exact ⟨r.val,hr,(native_subset D _ _).mpr qr,re⟩

theorem native_generic {J : D.left.Models KP} {α X P S : D.left.Domain} {H : M.Domain}
    (std : Standard J D.wLeft α X P S) :
    OldGeneric D.W P.val H ↔ M.MemberSubset H P.val ∧
      Generic_d D.left P S P (fun p => M.mem p.val H) := by
  have lift (sub : M.MemberSubset H P.val) (p) (hp : M.mem p H) :=
    D.ground.trans _ P.property p (sub p hp)
  constructor
  · rintro ⟨sub,⟨p,hp,_⟩,up,direct,meet⟩
    refine ⟨sub,fun a h => ⟨sub _ h,by intro e; subst a; exact KP.mem_irrefl_d J P (sub _ h)⟩,⟨⟨p,lift sub p hp⟩,hp⟩,?_,?_,?_⟩
    · intro a b ha hb ab
      exact up _ ha _ hb ((native_subset D _ _).mpr ((std.2.2 a b).mp ab).2.2)
    · intro a b ha hb
      obtain ⟨r,hr,ar,br⟩ := direct _ ha _ hb
      let z : D.left.Domain := ⟨r,lift sub r hr⟩
      exact ⟨z,hr,(std.2.2 z a).mpr ⟨sub _ hr,sub _ ha,(native_subset D _ _).mp ar⟩,
        (std.2.2 z b).mpr ⟨sub _ hr,sub _ hb,(native_subset D _ _).mp br⟩⟩
    · intro a ha E dense
      obtain ⟨r,hr,re⟩ := meet _ ha _ E.property ((native_dense D P E a).mpr
        ((dense_from std (show D.left.mem a P from sub _ ha)).mpr dense))
      exact ⟨⟨r,lift sub r hr⟩,hr,re⟩
  · rintro ⟨sub,gen⟩
    obtain ⟨a,ha⟩ := gen.inhabited
    refine ⟨sub,⟨a.val,ha,fun _ => Iff.rfl⟩,?_,?_,?_⟩
    · intro p hp q hq qp
      let x : D.left.Domain := ⟨p,lift sub p hp⟩
      let y : D.left.Domain := ⟨q,D.ground.trans _ P.property q hq⟩
      exact gen.upward x y hp hq ((std.2.2 x y).mpr ⟨sub _ hp,hq,(native_subset D _ _).mp qp⟩)
    · intro p hp q hq
      let x : D.left.Domain := ⟨p,lift sub p hp⟩
      let y : D.left.Domain := ⟨q,lift sub q hq⟩
      obtain ⟨z,hz,zx,zy⟩ := gen.directed x y hp hq
      exact ⟨z.val,hz,(native_subset D _ _).mpr ((std.2.2 z x).mp zx).2.2,
        (native_subset D _ _).mpr ((std.2.2 z y).mp zy).2.2⟩
    · intro p hp E ew dense
      let x : D.left.Domain := ⟨p,lift sub p hp⟩
      let y : D.left.Domain := ⟨E,ew⟩
      obtain ⟨z,hz,ze⟩ := gen.meets x hp y ((dense_from std
        (show D.left.mem x P from sub _ hp)).mp ((native_dense D P y x).mp dense))
      exact ⟨z.val,hz,ze⟩

end Collapses
#print axioms Collapses.native_generic
end UltimateL.Intro.WeakCollapse.Steel66
