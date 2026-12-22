import UltimateL_LevyReadReals
import YesMetaZFC.Model.Forcing.Ground.RealGround
import YesMetaZFC.Model.Forcing.Stage.NameMap.Identity
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

/-! # Capture of every tower real by one actual Lévy generic

A successor is asked for one real graph and one ordinal, not an entire
sequence of reals. Its witness is an ordinary name in that bounded
generic extension. Restriction of the assembled filter gives a regular
identity inclusion, so even the name itself survives in the union.
-/

namespace UltimateL.Sealing.Levy

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C

/-- A name witnessing a specified graph at a bounded stage witnesses the same
graph, with the very same name, in any larger collapse extending its filter. -/
theorem initial_name_persists {w δ : M.Domain} (s : InitialGeneric C w δ)
    {K P U : M.Domain} (high : Levy Z w δ K P U) (hw : M.IsOmega w)
    (below : M.MemberSubset s.height δ) {H : M.Domain → Prop}
    (gen : Generic_d M P U P H)
    (restriction : ∀ p, M.mem p s.carrier → (s.filter p ↔ H p))
    {D : Structure.{v}} {e : M.Domain → D.Domain} {x : D.Domain} {τ : M.Domain}
    (named : Fn_value_d Z e s.carrier s.order s.carrier w τ s.filter x) :
    Fn_value_d Z e P U P w τ H x := by
  obtain ⟨F,reg,old⟩ := initial_embedding C s.levy high s.ord below hw
  have pull : Pull_generic_d M F H = s.filter := by
    funext p
    apply propext
    constructor
    · rintro ⟨q,pq,hq⟩
      obtain ⟨hp,rfl⟩ := (old p q).mp pq
      exact (restriction p hp).mpr hq
    · intro hp
      have pC := (s.generic.proper p hp).1
      exact ⟨p,(old p p).mpr ⟨pC,rfl⟩,(restriction p pC).mp hp⟩
  let os := Levy.poset Z s.levy
  let oh := Levy.poset Z high
  have lifted := stage_extension_l os oh Z reg gen (pull.symm ▸ s.generic.inhabited)
  rw [pull] at lifted
  obtain ⟨i,value,full,inj⟩ := lifted
  have idF (p q : M.Domain) : Entry_d M p q F ↔ M.mem p s.carrier ∧ q = p :=
    (old p q).trans (and_congr_right fun _ => eq_comm)
  have keep a t (q : Qval_d M s.carrier s.order s.carrier s.filter t a) :=
    value a t t q (nmap_identity_l Z idF (qval_name_l q))
  obtain ⟨j,y,q,ground,fn,read⟩ := named
  have over a : Gval_d M P U P H a (i (j a)) := by
    obtain ⟨p,t,hp,ck,qt⟩ := ground a
    exact ⟨p,t,(restriction _ (s.generic.proper p hp).1).mp hp,ck,keep _ _ qt⟩
  let zS := preserves_zf_l os Z s.generic
  let zH := preserves_zf_l oh Z gen
  exact ⟨i ∘ j,i y,keep _ _ q,over,fn0_of_function_l (ZF.modelsKP zH)
    (image_function_l i inj full (fn0_function_l (ZF.modelsKP zS) fn)),
    read.image_l (KP.exists_pair (ZF.modelsKP zS)) zH.1 i inj full⟩

/-- A captured tower real acquires an ordinary stage name as soon as its
source model embeds into the stage over ground checks. The two copies
are only aligned on the ground, not on arbitrary source-model objects. -/
theorem initial_name_of_real_in_cut {w δ : M.Domain} (s : InitialGeneric C w δ)
    {A : Structure.{u}} {D : Structure.{v}} (ZA : A.Models ZF) (ZD : D.Models ZF)
    (i : FullMap M A) (e : FullMap M D) (f : FullMap A D)
    (j : FullMap A (extension_l M Z s.carrier s.order s.carrier s.filter))
    (towerBase : ∀ a, f.map (i.map a) = e.map a)
    (stageBase : ∀ a, Gval_d M s.carrier s.order s.carrier s.filter a (j.map (i.map a)))
    {x : A.Domain} (real : Fn0_d (e.map w) (e.map w) (f.map x)) :
    ∃ τ, Fn_value_d Z e.map s.carrier s.order s.carrier w τ s.filter (f.map x) := by
  let zs := preserves_zf_l (Levy.poset Z s.levy) Z s.generic
  have fx : Fn0_d (i.map w) (i.map w) x :=
    (fe_fn_image_l ZA.1 ZD.1 f.map f.inj f.full _ _ _).mpr
      (by simpa only [towerBase] using real)
  have fedge := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP ZA)) ZD.1
  have jedge := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZA)) zs.1
  obtain ⟨τ,_,v⟩ := value_name_l (j.map x)
  refine ⟨τ,j.map ∘ i.map,j.map x,v,stageBase,
    (fe_fn_image_l ZA.1 zs.1 j.map j.inj j.full _ _ _).mp fx,?_⟩
  intro p q
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := (e.full w p).mp (real.bound_l h).1
    obtain ⟨b,_,rfl⟩ := (e.full w q).mp (real.bound_l h).2
    rw [←towerBase a,←towerBase b] at h
    exact ⟨a,b,rfl,rfl,(jedge _ _ _).mp ((fedge _ _ _).mpr h)⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    rw [←towerBase a,←towerBase b]
    exact (fedge _ _ _).mp ((jedge _ _ _).mpr h)

/-- Repackage the n-th bounded filter as a stage on which local absorption
hypotheses and ordinary forcing names can be evaluated. -/
def CofinalInitials.atStage {w δ : M.Domain} (h : CofinalInitials C w δ)
    (n : Nat) : InitialGeneric C w δ :=
  ⟨h.height n,h.coords n,h.carrier n,h.order n,h.stage n,h.ordinal n,h.below n,
    h.filter n,h.generic n⟩

/-- Diagonalize an enumeration of demands together with the cofinal height
requests. Each demand is met in an actual member of the same coherent chain;
no persistence or abstract decision predicate is assumed. -/
theorem CofinalInitials.of_requests {w δ : M.Domain} {X : Type v}
    (count : ∃ m : Nat → M.Domain, Function.Surjective m)
    (requests : Nat → X) (ready : InitialGeneric C w δ → Prop)
    (met : InitialGeneric C w δ → X → Prop) (s₀ : InitialGeneric C w δ)
    (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, M.mem β δ → ∀ x, ∃ t, ready t ∧ M.mem β t.height ∧
      InitialGeneric.Extends C (s := s) (t := t) ∧ met t x) :
    ∃ h : CofinalInitials C w δ, (∀ n, ready (h.atStage C n)) ∧
      ∀ n, met (h.atStage C (n+1)) (requests n) := by
  classical
  obtain ⟨enum,onto⟩ := count
  let cap (n : Nat) (s : InitialGeneric C w δ) :=
    if M.mem (enum n) δ then enum n else s.height
  have capδ (n : Nat) (s : InitialGeneric C w δ) : M.mem (cap n s) δ := by
    by_cases h : M.mem (enum n) δ
    · simpa only [cap,ite_eq_left h] using h
    · simpa only [cap,ite_eq_right h] using s.below
  let Stage := {s : InitialGeneric C w δ // ready s}
  let nextS (n : Nat) (s : Stage) := next s.1 s.2 (cap n s.1) (capδ n s.1) (requests n)
  let succ (n : Nat) (s : Stage) : Stage :=
    ⟨Classical.choose (nextS n s),(Classical.choose_spec (nextS n s)).1⟩
  let run : Nat → Stage := Nat.rec ⟨s₀,hs₀⟩ succ
  let st (n : Nat) := (run n).val
  have step n : M.mem (cap n (st n)) (st (n+1)).height ∧
      InitialGeneric.Extends C (s := st n) (t := st (n+1)) ∧ met (st (n+1)) (requests n) :=
    (Classical.choose_spec (nextS n (run n))).2
  have mono i j (ij : i ≤ j) : InitialGeneric.Extends C (s := st i) (t := st j) := by
    induction ij with
    | refl => exact ⟨fun _ h => h,fun _ _ => Iff.rfl⟩
    | step ij ih => exact InitialGeneric.Extends.trans C ih (step _).2.1
  refine ⟨⟨fun n => (st n).height,fun n => (st n).coord,fun n => (st n).carrier,
    fun n => (st n).order,fun n => (st n).levy,fun n => (st n).ord,fun n => (st n).below,
    ?_,fun i j le => (mono i j le).1,fun n => (st n).filter,fun n => (st n).generic,
    fun i j le => (mono i j le).2⟩,fun n => (run n).property,fun n => (step n).2.2⟩
  intro β bδ
  obtain ⟨n,rfl⟩ := onto β
  exact ⟨n+1,by simpa only [cap,ite_eq_left bδ] using (step n).1⟩

section Tower
variable (c : Context.{u}) (w : Window c)
local_alias "ZG" => ZFC.models_zf_l c.C
local_alias "D" => extension_l c.M ZG w.P w.U w.P w.J
local_alias "ZD" => preserves_zf_l (ct_order_l ZG w.carrier w.order) ZG w.generic

/-- The same literal unbounded generic introduces no extraneous real graphs
and captures *every* function graph of the actual tower extension. The
successor need only give one bounded-stage name per request; its construction
from a local forcing/absorption argument is a separate mathematical step. -/
theorem collapse_real_match_of_absorbing_successors (e : FullMap c.M D)
    (ready : InitialGeneric c.C c.w c.δ → Prop)
    (s₀ : InitialGeneric c.C c.w c.δ) (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, c.M.mem β c.δ → ∀ x : D.Domain,
      Fn0_d (e.map c.w) (e.map c.w) x → ∃ t, ready t ∧ c.M.mem β t.height ∧
        InitialGeneric.Extends c.C (s := s) (t := t) ∧
        ∃ τ, Fn_value_d ZG e.map t.carrier t.order t.carrier c.w τ t.filter x)
    (seen : ∀ s, ready s → ∃ a, ∀ p, D.mem (e.map p) a ↔ s.filter p) :
    ∃ h : Collapse c, ∃ k : FullMap c.M (Collapse.extension c h),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
      (∀ x, Fn0_d (e.map c.w) (e.map c.w) x →
        ∃ τ y, Qval_d c.M h.P h.U h.P h.H τ y ∧ Fn0_d (k.map c.w) (k.map c.w) y ∧
          Fn_read_d e.map k.map y x) ∧
      (∀ y, Fn0_d (k.map c.w) (k.map c.w) y →
        ∃ x, Fn0_d (e.map c.w) (e.map c.w) x ∧ Fn_read_d k.map e.map x y) := by
  classical
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨objects,all⟩ := extension_countable_l (B := w.P) (R := w.U) (z := w.P)
    (G := w.J) ZG enum onto
  let Real := {x : D.Domain // Fn0_d (e.map c.w) (e.map c.w) x}
  obtain ⟨id,fi,_⟩ := fn0_identity_l (ZF.modelsKP ZD) (e.map c.w)
  let reals (n : Nat) : Real := if h : Fn0_d (e.map c.w) (e.map c.w) (objects n)
    then ⟨objects n,h⟩ else ⟨id,fi⟩
  have covers (x : Real) : ∃ n, (reals n).val = x.val := by
    obtain ⟨n,eq⟩ := all x.val
    have isReal := eq.symm ▸ x.property
    exact ⟨n,by simpa only [reals,dite_eq_left isReal] using eq⟩
  let met (s : InitialGeneric c.C c.w c.δ) (x : Real) :=
    ∃ τ, Fn_value_d ZG e.map s.carrier s.order s.carrier c.w τ s.filter x.val
  obtain ⟨st,valid,capture⟩ := CofinalInitials.of_requests c.C c.count reals ready met s₀ hs₀
    (fun s hs β hb x => next s hs β hb x.val x.property)
  obtain ⟨K,P,U,l⟩ := levy_exists ZG c.w c.δ
  let H (p : c.M.Domain) := ∃ n, st.filter n p
  have g := st.realize c.C l c.omega c.woodin w.rank
  let h : Collapse c := ⟨K,P,U,l,H,g⟩
  let o := Levy.poset ZG l
  obtain ⟨k,ground⟩ := check_map ZG o g
  have od := v_ordinal_l (pairs c.C) w.rank
  refine ⟨h,k,ground,?_,?_⟩
  · intro x fx
    obtain ⟨n,eq⟩ := covers ⟨x,fx⟩
    obtain ⟨τ,named⟩ := capture n
    let s := st.atStage c.C (n+1)
    have keep := initial_name_persists c.C s l c.omega (od.transitive _ s.below) g
      (fun p hp => (st.restriction c.C (n+1) hp).symm) named
    obtain ⟨j,y,q,jg,fn,read⟩ := keep
    have maps : j = k.map := funext fun a => (jg a).unique_l o ZG g (ground a)
    subst j
    change (reals n).val = x at eq
    change Fn_read_d e.map k.map y (reals n).val at read
    rw [eq] at read
    exact ⟨τ,y,q,fn,read⟩
  · intro y fy
    have bounded := Levy.bounded_hits c.C c.omega l c.woodin w.rank g
    have kept := st.keeps c.C l od e (fun n => seen _ (valid n))
    exact BoundedHits.transfer_by_graph c.C o g k ground bounded ZD e kept fy

end Tower

section Common
variable {A B : Structure.{u}} {O : Structure.{v}} (ZA : A.Models ZF)
    (ZB : B.Models ZF) (ZO : O.Models ZF) (a : FullMap M A) (b : FullMap M B)
    (f : FullMap A O) (g : FullMap B O)

include ZA ZB ZO in
private theorem common_image_of_read {w : M.Domain} {x : A.Domain} {y : B.Domain}
    (align : ∀ t, f.map (a.map t) = g.map (b.map t))
    (fx : Fn0_d (a.map w) (a.map w) x) (fy : Fn0_d (b.map w) (b.map w) y)
    (read : Fn_read_d a.map b.map y x) : f.map x = g.map y := by
  let ka := ZF.modelsKP ZA
  let ko := ZF.modelsKP ZO
  have rx := (fn0_function_l ka fx).1.1
  have im := image_function_l (hEN := ZO.1) (hPN := KP.exists_pair ko)
    f.map f.inj f.full (fn0_function_l ka fx)
  have rr := read.background_image_l f.map f.full rx
  exact (rr.image_eq_l ko (ZF.modelsKP ZB) g.map g.inj g.full
    (a.composed f).full (fun t => (align t).symm) fy im.1.1).symm

include ZO in
/-- Once both actual function graph transfers are known, aligned full
embeddings identify the Baire spaces as *sets* in the common model.
No assumption of equality of those spaces is made. -/
theorem baire_eq_of_mutual_reads {w : M.Domain} {R : A.Domain} {S : B.Domain}
    (rA : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.map w) R)
    (rB : Baire_d (kp_pair_l (ZF.modelsKP ZB)) (b.map w) S)
    (align : ∀ t, f.map (a.map t) = g.map (b.map t))
    (forth : ∀ x, Fn0_d (a.map w) (a.map w) x →
      ∃ y, Fn0_d (b.map w) (b.map w) y ∧ Fn_read_d a.map b.map y x)
    (back : ∀ y, Fn0_d (b.map w) (b.map w) y →
      ∃ x, Fn0_d (a.map w) (a.map w) x ∧ Fn_read_d b.map a.map x y) :
    f.map R = g.map S := by
  apply ZO.1.eq_of_same_members
  intro z
  rw [f.full,g.full]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have fx := fn0_of_function_l (ZF.modelsKP ZA) ((rA.2 x).mp hx)
    obtain ⟨y,fy,read⟩ := forth x fx
    exact ⟨y,(rB.2 y).mpr (fn0_function_l (ZF.modelsKP ZB) fy),
      (common_image_of_read ZA ZB ZO a b f g align fx fy read).symm⟩
  · rintro ⟨y,hy,rfl⟩
    have fy := fn0_of_function_l (ZF.modelsKP ZB) ((rB.2 y).mp hy)
    obtain ⟨x,fx,read⟩ := back y fy
    exact ⟨x,(rA.2 x).mpr (fn0_function_l (ZF.modelsKP ZA) fx),
      (common_image_of_read ZB ZA ZO b a g f (fun t => (align t).symm) fy fx read).symm⟩

end Common

#print axioms baire_eq_of_mutual_reads
#print axioms initial_name_of_real_in_cut
#print axioms initial_name_persists
#print axioms collapse_real_match_of_absorbing_successors

end UltimateL.Sealing.Levy
