import UltimateL_WoodinSteelSharpTraceAtoms
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {S : M.Domain} (rangeS : ∀ y, La_d (M:=M) S y ↔ ∃ x, e.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (e.map κ) U)
local_alias "u" => trace_filter W Z e ultra
local_alias "P" => nu_pred_structure_l J u W

include Z rangeS in
theorem native_owned (s : Nu_rep_m J κ) :
    ∃ Y, La_d (M:=M) S Y ∧ Fn0_d (e.map κ) Y (e.map s.graph) := by
  obtain ⟨A,ran⟩ := ZF.exists_range_of_setFunction W J s.function s.domain
  have fn : N.IsSetFunctionFromTo J s.graph κ A :=
    ⟨s.function,s.domain,fun i ik => (s.total_l J ik).imp fun y iy => ⟨(ran y).mpr ⟨i,iy⟩,iy⟩⟩
  exact ⟨e.map A,(rangeS _).mpr ⟨A,rfl⟩,image_fn0_weak_l K₀ Z.1 e.map e.inj e.full (fn0_of_function_l K₀ fn)⟩

include Z rangeS in
theorem legal_rep {g X : M.Domain} (inL : La_d (M:=M) S g)
    (ll : La_d (M:=M) S X) (gf : Fn0_d (e.map κ) X g) :
    ∃ t : Nu_rep_m J κ, e.map t.graph=g := by
  obtain ⟨t,rfl⟩ := (rangeS _).mp inL
  obtain ⟨Y,rfl⟩ := (rangeS _).mp ll
  have f := fn0_function_l K₀ ((image_fn0_weak_iff_l K₀ Z.1 e.map e.inj e.full).mpr gf)
  exact ⟨⟨t,f.1,f.2.1⟩,rfl⟩

include Z rangeS in
theorem value_rep {g x : M.Domain} (v : TraceValue (M:=M) S (e.map κ) U g x) :
    ∃ t : Nu_rep_m J κ, e.map t.graph=g := by
  obtain ⟨_,_,_,_,_,_,words,_,_,ga,_⟩ := v
  obtain ⟨gl,_,Y,ly,fy⟩ := (words _).mp ga
  exact legal_rep W Z e rangeS gl ly fy

include rangeS ultra in
theorem value_exists {w : M.Domain} (hw : M.IsOmega w) (wk : M.mem w (e.map κ))
    (dc : Dc_d I w) (cc : Ed_complete_d (e.map κ) (e.map κ) U) (f : Nu_rep_m J κ) :
    ∃ x, TraceValue (M:=M) S (e.map κ) U (e.map f.graph) x :=
  trace_window_value Z hw wk dc ultra cc (image_rep W Z e f) ((rangeS _).mpr ⟨_,rfl⟩)
    (native_owned W Z e rangeS f)

theorem shorten_native {X : M.Domain} (tr : M.TransitiveSet X) (f g : Nu_rep_m J κ)
    (fx : Fn0_d (e.map κ) X (e.map f.graph))
    (mem : Nu_pred_atom_d J (fun a => M.mem (e.map a) U) N.mem g f) :
    ∃ t : Nu_rep_m J κ, Fn0_d (e.map κ) X (e.map t.graph) ∧ nu_pred_class_l J u t = nu_pred_class_l J u g := by
  obtain ⟨D,du,good⟩ := mem
  obtain ⟨A,ar⟩ := ZF.exists_range_of_setFunction W J f.function f.domain
  obtain ⟨B,br⟩ := ZF.exists_range_of_setFunction W J g.function g.domain
  obtainₛ Y,y := ⟪A ∪ B⟫
  let F := f.graph
  let G := g.graph
  obtainₛ (point) t,tf,read := ⟪i ∈ κ ↦ x ∈ Y |
    (i ∈ D ∧ rd_entry0_sat_l(i,x,G)) ∨ (¬ i ∈ D ∧ rd_entry0_sat_l(i,x,F))⟫ using J
  case value =>
    intro i ik
    by_cases id : N.mem i D
    · obtain ⟨x,ix⟩ := g.total_l J ik
      exact ⟨x,(y x).mpr (.inr ((br x).mpr ⟨i,ix⟩)),.inl ⟨id,ix⟩,
        fun a ha => g.function.2 _ _ _ ix (ha.resolve_right (fun h => h.1 id)).2⟩
    · obtain ⟨x,ix⟩ := f.total_l J ik
      exact ⟨x,(y x).mpr (.inl ((ar x).mpr ⟨i,ix⟩)),.inr ⟨id,ix⟩,
        fun a ha => f.function.2 _ _ _ ix (ha.resolve_left (fun h => id h.1)).2⟩
  let s : Nu_rep_m J κ := ⟨t,tf.1,tf.2.1⟩
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  let st := image_rep W Z e s
  refine ⟨s,fn0_of_function_l K ⟨st.function,st.domain,?_⟩,(nu_pred_class_eq_l J u s g).mpr ⟨D,du,?_⟩⟩
  · intro j jk
    obtain ⟨i,ik,rfl⟩ := (e.full κ j).mp jk
    obtain ⟨x,_,ix⟩ := tf.2.2 i ik
    refine ⟨e.map x,?_,(ent i x t).mp ix⟩
    rcases ((read i x).mp ix).2 with ⟨id,gx⟩|⟨_,fq⟩
    · obtain ⟨x',y',ix',iy',xy⟩ := good i id
      obtain rfl := g.function.2 _ _ _ gx ix'
      exact tr _ (fx.bound_l ((ent i y' f.graph).mp iy')).2 _ (e.mem.mpr xy)
    · exact (fx.bound_l ((ent _ _ _).mp fq)).2
  · intro i id
    obtain ⟨x,_,ix,_,_⟩ := good i id
    exact ⟨x,x,(read i x).mpr ⟨(u.bounds D du) i id,.inl ⟨id,ix⟩⟩,ix,rfl⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
