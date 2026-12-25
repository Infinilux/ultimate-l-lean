import UltimateL_WoodinIssue30RichLevy
/-! # Transfer all dense requirements when changing the local ZFC background. -/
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
namespace Rich
variable (z : N.Models ZFC) (km : M.Models KP) {e : FullMap N M}
local_alias "kN" => ZF.modelsKP (ZFC.models_zf_l z)
local_alias "iN" => kp_pair_l kN
local_alias "iM" => kp_pair_l km
variable {F A' B' S' w' V' : N.Domain}
include z km

variable {g : M.Domain → Prop}

omit z km in
theorem same_generic {A S T : M.Domain} {g : M.Domain → Prop}
    (same : ∀ a b, Entry_d M a b S ↔ Entry_d M a b T)
    (h : Generic_d M A S A g) : Generic_d M A T A g := by
  refine ⟨h.proper,h.inhabited,?_,?_,?_⟩
  · exact fun p q hp hq pq => h.upward p q hp hq ((same _ _).mpr pq)
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := h.directed p q hp hq
    exact ⟨r,hr,(same _ _).mp rp,(same _ _).mp rq⟩
  · intro p hp D dense
    apply h.meets p hp D
    rintro q ⟨hq,ne,qp⟩
    obtain ⟨r,⟨hr,ne',rq⟩,rd⟩ := dense q ⟨hq,ne,(same _ _).mp qp⟩
    exact ⟨r,⟨hr,ne',(same _ _).mpr rq⟩,rd⟩

theorem up (r : Rich e) (proper : ∀ a, g a → M.mem a (e.map A'))
    (gen : Generic_d N A' S' A' (fun p => g (e.map p))) :
    Generic_d M (e.map A') (e.map S') (e.map A') g := by
  have ee a b := link_entry kN km.1 e a b S'
  have low a (h : g a) := (e.full A' a).mp (proper _ h)
  refine ⟨fun a h => ⟨proper _ h,fun eq => KP.mem_irrefl_d km _ (eq ▸ proper a h)⟩,?_,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := gen.inhabited
    exact ⟨e.map a,ha⟩
  · intro a b ha hb ab
    obtain ⟨p,_,rfl⟩ := low a ha
    obtain ⟨q,hq,rfl⟩ := (e.full A' b).mp hb
    exact gen.upward p q ha hq ((ee _ _).mpr ab)
  · intro a b ha hb
    obtain ⟨p,_,rfl⟩ := low a ha
    obtain ⟨q,_,rfl⟩ := low b hb
    obtain ⟨c,hc,cp,cq⟩ := gen.directed p q ha hb
    exact ⟨e.map c,hc,(ee _ _).mp cp,(ee _ _).mp cq⟩
  · intro a ha D dense
    obtain ⟨p,_,rfl⟩ := low a ha
    obtain ⟨T,cap⟩ := KP.intersection_exists_d km (e.map A') D
    obtain ⟨F,rfl⟩ := r A' T (fun y h => ((cap y).mp h).1)
    obtain ⟨b,hb,bd⟩ := gen.meets p ha F (by
      rintro q ⟨hq,ne,qp⟩
      obtain ⟨x,⟨hx,nx,xq⟩,xd⟩ := dense (e.map q)
        ⟨e.mem.mpr hq,fun h => ne (e.inj h),(ee _ _).mp qp⟩
      obtain ⟨c,hc,rfl⟩ := (e.full A' x).mp hx
      exact ⟨c,⟨hc,fun h => nx (congrArg e.map h),(ee _ _).mpr xq⟩,
        e.mem.mp ((cap _).mpr ⟨hx,xd⟩)⟩)
    exact ⟨e.map b,hb,((cap _).mp (e.mem.mpr bd)).2⟩

theorem lower (r : Rich e) {R : M.Domain} (O : Cond_order_d M (e.map A') R (e.map A'))
    (gen : Generic_d M (e.map A') R (e.map A') g)
    (read : ∀ a b, Entry_d N a b S' ↔
      N.mem a A' ∧ N.mem b A' ∧ Entry_d M (e.map a) (e.map b) R) :
    Generic_d N A' S' A' (fun p => g (e.map p)) := by
  obtain ⟨T,_,gt,law⟩ := r.down z km A' R O gen
  exact same_generic (fun a b => (law a b).trans (read a b).symm) gt

end Rich
#print axioms Rich.up
#print axioms Rich.lower
end UltimateL.Intro.WeakCollapse.Steel66
