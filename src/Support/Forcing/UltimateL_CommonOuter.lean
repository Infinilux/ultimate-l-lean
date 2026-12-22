import UltimateL_WellFoundedTrace
import YesMetaZFC.Model.SmallGraph.ZFC
import YesMetaZFC.Model.Forcing.Ground.Graph
import YesMetaZFC.Model.Forcing.Extension.Choice

/-!
# Canonical comparison for §3.7

Compute the maps into the well-founded small graph model, then shrink
a countable elementary hull to keep the common target in universe u.
No compatibility of the two forcing filters is used at this step.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- Build the common fully transitive image of a well-founded structure. -/
noncomputable def canonicalCopy (ext : Extensional M) (wf : WellFounded M.mem) :
    FullMap M sg_structure.{u} where
  map := ground_map_l M wf
  inj := ground_map_injective_l M wf ext
  full := ground_map_full_l M wf

theorem FullMap.unique (wf : WellFounded M.mem) (ext : Extensional N)
    (f g : FullMap M N) (a : M.Domain) : f.map a = g.map a := by
  induction a using wf.induction with
  | h a ih =>
    apply ext.eq_of_same_members
    intro x
    rw [f.full,g.full]
    exact ⟨fun ⟨y,hy,eq⟩ => ⟨y,hy,(ih y hy).symm.trans eq⟩,
      fun ⟨y,hy,eq⟩ => ⟨y,hy,(ih y hy).trans eq⟩⟩

def FullMap.composed {O : Structure} (f : FullMap M N) (g : FullMap N O) : FullMap M O where
  map x := g.map (f.map x)
  inj := g.inj.comp f.inj
  full x y := by
    rw [g.full]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (f.full x b).mp hb
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨f.map a,f.mem.mpr ha,rfl⟩

/-- A countable model has an isomorphic copy in every universe. -/
theorem countable_copy (z : N.Models ZF) (enum : Nat → N.Domain)
    (onto : Function.Surjective enum) :
    ∃ O : Structure.{u}, O.Models ZF ∧
      ∃ r : O.Domain → N.Domain, Function.Injective r ∧ Function.Surjective r ∧
        ∀ x y, O.mem x y ↔ N.mem (r x) (r y) := by
  let code (b : N.Domain) : Nat := Classical.choose (onto b)
  have decode (b : N.Domain) : enum (code b) = b := Classical.choose_spec (onto b)
  let X := ULift.{u} {n : Nat // code (enum n) = n}
  let index (x : X) := x.down.val
  let e (x : X) := enum (index x)
  have inj : Function.Injective e := by
    intro x y eq
    have h := congrArg code eq
    have same : index x = index y := x.down.property.symm.trans (h.trans y.down.property)
    exact congrArg ULift.up (Subtype.ext same : x.down = y.down)
  have sur : Function.Surjective e := fun a =>
    ⟨⟨⟨code a,congrArg code (decode a)⟩⟩,decode a⟩
  obtain ⟨a,_⟩ := sur (enum 0)
  let O : Structure.{u} := ⟨X,⟨a⟩,fun x y => N.mem (e x) (e y)⟩
  have mem (x y : O.Domain) : O.mem x y ↔ N.mem (e x) (e y) := Iff.rfl
  refine ⟨O,⟨⟨?_⟩,?_⟩,e,inj,sur,mem⟩
  · intro x y same
    apply inj
    apply z.1.eq_of_same_members
    intro b
    obtain ⟨a,rfl⟩ := sur b
    exact same a
  · intro φ hφ
    apply (Structure.satisfiesSentence_iff O φ).mpr
    intro free
    let ρ : Env O 0 := ⟨Fin.elim0,free⟩
    apply (formula_image_l e sur mem φ.formula ρ).mpr
    exact (Formula.closed_env_l φ.formula φ.freeClosed (funext fun i => i.elim0)).mp
      ((Structure.satisfiesSentence_iff N φ).mp (z.2 φ hφ) (fun i => e (free i)))

open FirstOrderSemantics in
/-- Replace a possibly large ambient structure by a countable elementary
hull, retaining all members of the specified list. -/
theorem joint_hull (z : N.Models ZF) (v : Nat → N.Domain) :
    ∃ O : Structure.{u}, O.Models ZF ∧
      ∃ r : O.Domain → N.Domain, Function.Injective r ∧
        (∀ x y, O.mem x y ↔ N.mem (r x) (r y)) ∧
        ∀ n, ∃ x, r x = v n := by
  obtain ⟨A,el,keep,enum,onto⟩ := countable_elementary_l (model_l N) v
  let B := reduct A.structure_m
  have bz : B.Models ZF := (submodel_models_l A el z.1 ZF).mpr z
  obtain ⟨O,zo,r,inj,sur,mem⟩ := countable_copy.{u,v} bz enum onto
  refine ⟨O,zo,fun x => (r x).val,fun _ _ h => inj (Subtype.ext h),mem,?_⟩
  intro n
  obtain ⟨x,hx⟩ := sur ⟨v n,keep n⟩
  exact ⟨x,congrArg Subtype.val hx⟩

theorem factor_full {O : Structure.{u}}
    (r : O.Domain → N.Domain) (inj : Function.Injective r)
    (mem : ∀ x y, O.mem x y ↔ N.mem (r x) (r y))
    (e : FullMap M N) (keep : ∀ a, ∃ x, r x = e.map a) :
    ∃ f : FullMap M O, ∀ a, r (f.map a) = e.map a := by
  let j (a : M.Domain) := Classical.choose (keep a)
  have hj (a : M.Domain) : r (j a) = e.map a := Classical.choose_spec (keep a)
  have ji : Function.Injective j := by
    intro x y eq
    exact e.inj ((hj x).symm.trans ((congrArg r eq).trans (hj y)))
  refine ⟨⟨j,ji,?_⟩,hj⟩
  intro a y
  rw [mem,hj,e.full]
  exact ⟨fun ⟨x,hx,ex⟩ => ⟨x,hx,inj ((hj _).trans ex)⟩,
    fun ⟨x,hx,ex⟩ => ⟨x,hx,(hj _).symm.trans (congrArg r ex)⟩⟩

/-- Any two countable externally well-founded ZF models have full
maps into a single model. Equality there is exactly equality of the
canonical collapses, with no assumption on relative genericity. -/
theorem common_outer {D : Structure.{u}}
    (z : M.Models ZF) (w : WellFounded M.mem)
    (cn : ∃ l : Nat → M.Domain, Function.Surjective l)
    (z' : D.Models ZF) (w' : WellFounded D.mem)
    (cn' : ∃ l : Nat → D.Domain, Function.Surjective l) :
    ∃ O : Structure.{u}, O.Models ZF ∧ ∃ e : FullMap M O, ∃ f : FullMap D O,
      ∀ x y, e.map x = f.map y ↔ ground_map_l M w x = ground_map_l D w' y := by
  obtain ⟨a,ha⟩ := cn
  obtain ⟨b,hb⟩ := cn'
  let l := canonicalCopy z.1 w
  let r := canonicalCopy z'.1 w'
  let v : Nat → sg_structure.{u}.Domain := fun n =>
    if n % 2 = 0 then l.map (a (n / 2)) else r.map (b (n / 2))
  obtain ⟨O,zo,p,inj,mem,keep⟩ :=
    joint_hull.{u,u+1} (ZFC.models_zf_l sg_project_zfc) v
  obtain ⟨e,eq⟩ := factor_full p inj mem l (fun x => by
    obtain ⟨n,rfl⟩ := ha x
    obtain ⟨t,ht⟩ := keep (2*n)
    exact ⟨t,ht.trans (by simp [v])⟩)
  obtain ⟨f,fq⟩ := factor_full p inj mem r (fun x => by
    obtain ⟨n,rfl⟩ := hb x
    obtain ⟨t,ht⟩ := keep (2*n+1)
    exact ⟨t,ht.trans (by
      unfold v
      rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega])⟩)
  refine ⟨O,zo,e,f,fun x y => ?_⟩
  change e.map x = f.map y ↔ l.map x = r.map y
  rw [← eq,← fq]
  exact ⟨congrArg p,fun h => inj h⟩

theorem forcing_wf (Z : M.Models ZF) (wf : WellFounded M.mem)
    {P U z : M.Domain} {J : M.Domain → Prop} (ord : Cond_order_d M P U z)
    (g : Generic_d M P U z J) : WellFounded (extension_l M Z P U z J).mem := by
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨e,ck,full,inj⟩ := check_map_l ord Z g gp
  exact extension_wellFounded_l ord Z g (g.proper p gp).1 e ck full inj wf

/-- The whole real line is universally Baire: use the constant sequence
of full open sets for the dense opens and the full open as approximation. -/
theorem real_ub (Z : M.Models ZF) (w R : M.Domain) :
    UniversalBaire (M := M) w R R := by
  intro X T f top cont
  obtain ⟨F,hF,val⟩ := fn0_constant_l (ZF.modelsKP Z) (A := w) top.1.1
  refine ⟨F,⟨hF,?_⟩,X,top.1.1,?_⟩
  · intro i _ D _ hd U hu x hx
    obtain ⟨_,rfl⟩ := (val i D).mp hd
    exact ⟨x,hx,top.1.2.1 U hu x hx⟩
  · intro x hx _
    obtain ⟨y,hy,hxy⟩ := cont.1.2.1 x hx
    exact ⟨fun _ => ⟨y,hy,hxy,hy⟩,fun _ => hx⟩

/-- In a common ambient model the comparison of the two Γ's already
entails comparison of real spaces. No agreement on higher power sets
is used. -/
theorem real_image_of_gamma {O : Structure} (Z : M.Models ZF)
    (ZN : N.Models ZF) (ext : Extensional O) (e : FullMap M O) (f : FullMap N O)
    {w R Γ : M.Domain} {u S Λ : N.Domain}
    (h : TopGamma (M:=M) w R Γ) (k : TopGamma (M:=N) u S Λ)
    (eq : e.map Γ = f.map Λ) : e.map R = f.map S := by
  have l : O.mem (e.map R) (f.map Λ) :=
    eq ▸ e.mem.mpr ((h R).mpr ⟨fun _ p => p,real_ub Z w R⟩)
  have r : O.mem (f.map S) (e.map Γ) :=
    eq.symm ▸ f.mem.mpr ((k S).mpr ⟨fun _ p => p,real_ub ZN u S⟩)
  obtain ⟨A,ha,ea⟩ := (f.full _ _).mp l
  obtain ⟨B,hb,eb⟩ := (e.full _ _).mp r
  apply ext.eq_of_same_members
  intro x
  constructor
  · intro hx
    rw [← ea] at hx
    obtain ⟨y,hy,rfl⟩ := (f.full _ _).mp hx
    exact f.mem.mpr (((k A).mp ha).1 y hy)
  · intro hx
    rw [← eb] at hx
    obtain ⟨y,hy,rfl⟩ := (e.full _ _).mp hx
    exact e.mem.mpr (((h B).mp hb).1 y hy)

end UltimateL.Sealing
