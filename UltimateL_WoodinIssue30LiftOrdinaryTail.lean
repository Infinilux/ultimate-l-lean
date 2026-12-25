import UltimateL_WoodinIssue30CoverByTail
/-! # Transport through the same front isomorphism, including actual tail names. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {B M N : Structure.{0}} (z : B.Models ZF) (Z : M.Models ZF)
  (W : N.Models ZF) (p : FullMap B M) (q : FullMap B N)
  {P R A V : B.Domain} {f : M.Domain → Prop} {g : N.Domain → Prop}
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "E" => extension_l M Z (p.map P) (p.map R) (p.map P) f
local_alias "F" => extension_l N W (q.map P) (q.map R) (q.map P) g

def SameExtension (P R : B.Domain) (f : M.Domain → Prop) (g : N.Domain → Prop) : Prop :=
  Miso_over_d E F
    (fun x => Gval_d M (p.map P) (p.map R) (p.map P) f (p.map x))
    (fun x => Gval_d N (q.map P) (q.map R) (q.map P) g (q.map x))

theorem full_iso {L : Sort _} {a : L → M.Domain → Prop} {b : L → N.Domain → Prop}
    (h : Miso_over_d M N a b) :
    ∃ u : FullMap M N, Function.Surjective u.map ∧
      ∀ x y, a x y ↔ b x (u.map y) := by
  obtain ⟨e,mem,inj,onto,over⟩ := h
  have full : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y := by
    intro x y
    obtain ⟨a,rfl⟩ := onto y
    exact ⟨fun h => ⟨a,(mem _ _).mpr h,rfl⟩,by
      rintro ⟨u,h,eq⟩
      exact (mem _ _).mp (inj eq ▸ h)⟩
  exact ⟨⟨e,inj,full⟩,onto,over⟩

theorem front_of_same
    (O : Cond_order_d M (p.map P) (p.map R) (p.map P))
    (gen : Generic_d M (p.map P) (p.map R) (p.map P) f)
    (iso : SameExtension Z W p q P R f g) :
    AtFront p q W P R f g := by
  obtain ⟨e,_,over⟩ := full_iso iso
  obtain ⟨i,base⟩ := check_embedding Z O gen
  exact ⟨i.composed e,realized_image i e (represented Z O gen i base),
    fun b => (over b _).mp (base _)⟩

theorem em_comp {L : Structure.{0}} (i : FullMap M L) {t : B.Domain → Prop} :
    Em_generic_d i.map (Em_generic_d p.map t) = Em_generic_d (N:=L) (p.composed i).map t := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨p.map a,⟨a,ha,rfl⟩,rfl⟩

theorem em_comap (h : ∀ x, f x → M.mem x (p.map A)) :
    Em_generic_d p.map (f ∘ p.map) = f := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro hx
    obtain ⟨a,_,rfl⟩ := (p.full A x).mp (h x hx)
    exact ⟨a,hx,rfl⟩

variable {t : B.Domain → Prop}
include z in
theorem lift_tail (O : Cond_order_d M (p.map P) (p.map R) (p.map P))
    (gen : Generic_d M (p.map P) (p.map R) (p.map P) f)
    (D : Cond_order_d N (q.map P) (q.map R) (q.map P))
    (gen' : Generic_d N (q.map P) (q.map R) (q.map P) g)
    (iso : SameExtension Z W p q P R f g)
    (i : FullMap M E) (own : ∀ a, Gval_d M (p.map P) (p.map R) (p.map P) f a (i.map a))
    (j : FullMap N F) (own' : ∀ a, Gval_d N (q.map P) (q.map R) (q.map P) g a (j.map a))
    (o : Cond_order_d B A V A)
    (h : Generic_d E ((p.composed i).map A) ((p.composed i).map V)
      ((p.composed i).map A) (Em_generic_d (p.composed i).map t)) :
    Generic_d F ((q.composed j).map A) ((q.composed j).map V)
      ((q.composed j).map A) (Em_generic_d (q.composed j).map t) ∧
    SameExtension (preserves_zf_l O Z gen) (preserves_zf_l D W gen') (p.composed i)
      (q.composed j) A V (Em_generic_d (p.composed i).map t)
      (Em_generic_d (q.composed j).map t) := by
  let ze := preserves_zf_l O Z gen
  let zf := preserves_zf_l D W gen'
  obtain ⟨φ,onto,over⟩ := full_iso iso
  have eq : φ.map ∘ (p.composed i).map = (q.composed j).map := by
    funext a
    exact ((over a _).mp (own _)).unique_l D W gen' (own' _)
  have order := image_cond_order_l (ZF.modelsKP z) ze.1
    (p.composed i).map (p.composed i).inj (p.composed i).full o
  obtain ⟨h',is⟩ := iso_extension_l ze zf φ.map onto (fun _ _ => φ.mem.symm) order h
  have ee := em_comp (p.composed i) φ (t:=t)
  have ee' : Em_generic_d φ.map (Em_generic_d (p.composed i).map t) =
      Em_generic_d (q.composed j).map t := ee.trans (congrArg (fun x => Em_generic_d x t) eq)
  have moved := is.comp_l (p.composed i).map
  rw [ee',show φ.map ((p.composed i).map A) = _ from congrFun eq A,
    show φ.map ((p.composed i).map V) = _ from congrFun eq V] at h' moved
  refine ⟨h',?_⟩
  have eqa (a) : φ.map ((p.composed i).map a) = (q.composed j).map a := congrFun eq a
  simp only [eqa] at moved
  exact moved

#print axioms front_of_same
#print axioms lift_tail
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
