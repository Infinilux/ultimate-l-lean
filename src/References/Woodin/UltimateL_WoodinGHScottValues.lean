import UltimateL_WoodinGHScottOrder

/-! Set-sized transitive windows for the ordinary ultrapower.
Changing a representative off a large set keeps predecessors in the
same window. This gives the two halves of the collapse equation. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNuValue / ghNuValue_m (κ U f x) in M using Z.1 :=
  ⟪∃ X A L B F, (∀ y ∈ X, y ⊆ X) ∧ Rq_words_d(κ,X,A) ∧ GhNuOrder(A,U,L) ∧
    wc_map_sat_l(A,L,B,F) ∧ f ∈ A ∧ rd_entry0_sat_l(f,x,F)⟫

variable {ω κ X U f g x : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (dc : Dc_d J ω) (ultra : Maximal_d (ℳ := M) κ U) (cc : Ed_complete_d κ κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

include Z in
theorem gh_nu_rep (v : GhNuValue (M := M) κ U f x) : ∃ s : Nu_rep_m J κ, s.graph = f := by
  obtain ⟨X,A,_,_,_,_,words,_,_,fa,_⟩ := v
  have fn := fn0_function_l K ((words f).mp fa)
  exact ⟨⟨f,fn.1,fn.2.1⟩,rfl⟩

include hw wk dc ultra cc in
theorem gh_nu_value (s : Nu_rep_m J κ) : ∃ x, GhNuValue (M := M) κ U s.graph x := by
  obtain ⟨V,ran⟩ := ZF.exists_range_of_setFunction Z J s.function s.domain
  obtain ⟨X,xt⟩ := ZF.tc_exists_l J Z V
  have sf : M.IsSetFunctionFromTo J s.graph κ X := by
    refine ⟨s.function,s.domain,fun i ik => ?_⟩
    obtain ⟨y,iy⟩ := s.total_l J ik
    exact ⟨y,xt.1 V xt.2.1 y ((ran y).mpr ⟨i,iy⟩),iy⟩
  obtain ⟨A,space⟩ := ZF.exists_functionSpace Z J κ X
  have words := (rq_words_l Z).mpr space
  obtainₛ L,_lr,law := ⟪f,g ∈ A | GhNuMem(U,f,g)⟫ using J
  obtain ⟨B,F,h⟩ := wc_map_exists_l Z (gh_nu_wf Z hw wk dc ultra cc words law)
  have sa := (space s.graph).mpr sf
  obtain ⟨x,_,sx⟩ := h.function.2.1 _ sa
  exact ⟨x,X,A,L,B,F,xt.1,words,law,h,sa,sx⟩

include ultra in
theorem gh_shorten_rep (tr : M.TransitiveSet X) (f g : Nu_rep_m J κ)
    (fx : Fn0_d κ X f.graph) (mem : Nu_mem_d J U g f) :
    ∃ t : Nu_rep_m J κ, Fn0_d κ X t.graph ∧ nu_class_l J ultra.1 t = nu_class_l J ultra.1 g := by
  obtain ⟨D,du,h⟩ := mem
  let G := g.graph
  let F := f.graph
  obtainₛ (point) t,tf,read := ⟪i ∈ κ ↦ x ∈ X |
    (i ∈ D ∧ rd_entry0_sat_l(i,x,G)) ∨ (¬ i ∈ D ∧ rd_entry0_sat_l(i,x,F))⟫ using J
  case value =>
    intro i ik
    by_cases id : M.mem i D
    · obtain ⟨x,y,ix,iy,xy⟩ := h i id
      exact ⟨x,tr y (fx.bound_l iy).2 x xy,.inl ⟨id,ix⟩,
        fun z hz => g.function.2 _ _ _ ix (hz.resolve_right (fun k => k.1 id)).2⟩
    · obtain ⟨y,yx,iy⟩ := fx.2.1 i ik
      exact ⟨y,yx,.inr ⟨id,iy⟩,
        fun z hz => f.function.2 _ _ _ iy (hz.resolve_left (fun k => id k.1)).2⟩
  let s : Nu_rep_m J κ := ⟨t,tf.1,tf.2.1⟩
  refine ⟨s,fn0_of_function_l K tf,(nu_class_eq_l J ultra.1 s g).mpr ⟨D,du,?_⟩⟩
  intro i id
  obtain ⟨x,_,ix,_⟩ := h i id
  exact ⟨x,x,(read i x).mpr ⟨ultra.1.1 D du i id,.inl ⟨id,ix⟩⟩,ix,rfl⟩

include ultra in
theorem gh_nu_down {s : Nu_rep_m J κ} (v : GhNuValue (M := M) κ U s.graph x)
    {y} (yx : M.mem y x) : ∃ t : Nu_rep_m J κ, GhNuValue (M := M) κ U t.graph y ∧
      (N).mem (nu_class_l J ultra.1 t) (nu_class_l J ultra.1 s) := by
  obtain ⟨X,A,L,B,F,tr,words,law,h,sa,sx⟩ := v
  have xb := (h.function.bound_l sx).2
  obtain ⟨a,aa,as',ay⟩ := (h.equation _ sa x xb sx y (h.transitive _ xb _ yx)).mp yx
  have val : GhNuValue (M := M) κ U a y := ⟨X,A,L,B,F,tr,words,law,h,aa,ay⟩
  obtain ⟨t,rfl⟩ := gh_nu_rep Z val
  exact ⟨t,val,((law _ _).mp as').2.2⟩

include ultra in
theorem gh_nu_up {s : Nu_rep_m J κ} (v : GhNuValue (M := M) κ U s.graph x)
    {p : (N).Domain} (m : (N).mem p (nu_class_l J ultra.1 s)) :
    ∃ t : Nu_rep_m J κ, nu_class_l J ultra.1 t = p ∧ ∃ y, M.mem y x ∧ GhNuValue (M := M) κ U t.graph y := by
  obtain ⟨X,A,L,B,F,tr,words,law,h,sa,sx⟩ := v
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  obtain ⟨t,tf,eq⟩ := gh_shorten_rep Z ultra tr s g ((words _).mp sa) m
  have ts : (N).mem (nu_class_l J ultra.1 t) (nu_class_l J ultra.1 s) := eq.symm ▸ m
  have ta := (words _).mpr tf
  obtain ⟨y,yb,ty⟩ := h.function.2.1 _ ta
  exact ⟨t,eq,y,(h.equation _ sa x (h.function.bound_l sx).2 sx y yb).mpr
    ⟨t.graph,ta,(law _ _).mpr ⟨ta,sa,ts⟩,ty⟩,X,A,L,B,F,tr,words,law,h,ta,ty⟩

#print axioms gh_nu_rep
#print axioms gh_nu_value
#print axioms gh_shorten_rep
#print axioms gh_nu_down
#print axioms gh_nu_up
end UltimateL.Intro.RankMarker
