import UltimateL_Intro_PreorderHeight

/-!
# The Θ diagonal argument, without choice

If all nonzero ordinals below Θ were presented by a real code, then
using zero as the default on invalid codes would give a surjection onto
Θ. A code for the full ternary relation is invalid when B is inhabited,
since the induced relation is then reflexive.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF) {b : Basis M} {R B c α θ : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem invalid_code (valid : b.Valid Z R) (inh : ∃ x, M.mem x R ∧ M.mem x B) :
    ∃ c, M.mem c R ∧ ∀ α, ¬ Presents b R B c α := by
  obtain ⟨x,hx,hb⟩ := inh
  obtain ⟨e,step,he⟩ := valid.reals.1.1.2 _ valid.digit
  have ne : b.d ≠ e := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) e (eq ▸ step.predecessor_mem)
  obtain ⟨empty,hempty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain ⟨c,hc⟩ := Category.char_exists Z valid.digit he empty
  refine ⟨c,(valid.reals.2 c).mpr (fn0_function_l _ hc.1),?_⟩
  rintro α ⟨_,f,hf,_,law⟩
  have all : Read b c x x x := by
    intro _ _ _ _ _ _ i hi _ _ _ _ hit
    exact hempty _ ((hc.digit ne hi).mp hit)
  obtain ⟨i,_,hi⟩ := hf.2.1 x hx
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i
    ((below_iff Z (fn0_function_l (ZF.modelsKP Z) hf) hi hi).mp
      ((law x hx x hx).mp ⟨x,hx,hb,all⟩))

theorem diagonal (valid : b.Valid Z R) (inh : ∃ x, M.mem x R ∧ M.mem x B)
    (ht : Theta I R θ)
    (all : ∀ α, M.mem α θ → (∃ i, M.mem i α) → ∃ c, M.mem c R ∧ Presents b R B c α) :
    False := by
  obtain ⟨e,he,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ht.2.1.1
  have empty i (h : M.mem i e) := min i (ht.1.transitive e he i h) h
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ (point) f,fn,law := ⟪c ∈ R ↦ a ∈ θ |
    (a ∈ θ ∧ Height(w,T,U,V,E,d,R,B,c,a)) ∨
      (a = e ∧ ¬(∃ o ∈ θ, Height(w,T,U,V,E,d,R,B,c,o)))⟫ using I
  case value =>
    intro c _
    by_cases h : ∃ a, M.mem a θ ∧ Presents b R B c a
    · obtain ⟨a,ha,hp⟩ := h
      exact ⟨a,ha,Or.inl ⟨ha,hp⟩,fun o k =>
        k.elim (fun ho => Presents.unique Z hp ho.2) (fun fail => (fail.2 ⟨a,ha,hp⟩).elim)⟩
    · exact ⟨e,he,Or.inr ⟨rfl,h⟩,fun o k =>
        k.elim (fun ho => (h ⟨o,ho⟩).elim) (fun h' => h'.1.symm)⟩
  apply ht.2.1.2
  refine ⟨f,fn,?_⟩
  intro a ha
  by_cases nz : ∃ i, M.mem i a
  · obtain ⟨c,hc,hp⟩ := all a ha nz
    exact ⟨c,hc,(law c a).mpr ⟨hc,Or.inl ⟨ha,hp⟩⟩⟩
  · have eq := Z.1.eq_of_same_members a e (fun i =>
      iff_of_false (fun h => nz ⟨i,h⟩) (empty i))
    obtain ⟨c,hc,bad⟩ := invalid_code Z valid inh
    exact ⟨c,hc,(law c a).mpr ⟨hc,Or.inr ⟨eq,fun ⟨o,_,ho⟩ => bad o ho⟩⟩⟩

end UltimateL.Intro.Wadge
