import UltimateL_Intro_ResponseTree

/-!
# Turning response trees into actual Baire certificates

An internal sequence of disjoint frontiers selects a unique state at each
residual point, with the legal transition property proved by disjointness.
There is no enumeration of the model's naturals from the outside.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable {M : Structure.{u}} {w R A X τ f S F E r L : M.Domain}


variable {T x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate AtLevel / atLevel_m (T F i x) in M :=
  ⟪∃ L, entry_sat_l(i,L,T) ∧ ∃ s ∈ L, entry_sat_l(s,x,F)⟫

set_predicate Thread / thread_m (w S F E r x g) in M using Z.1,Z :=
  ⟪fn0_sat_l(w,S,g) ∧
    (∀ e ∈ w, (∀ y, ¬ y ∈ e) → entry_sat_l(e,r,g)) ∧
    (∀ i ∈ w, ∀ s, entry_sat_l(i,s,g) → entry_sat_l(s,x,F)) ∧
    ∀ i ∈ w, ∀ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) →
      ∀ s t, entry_sat_l(i,s,g) → entry_sat_l(j,t,g) → Plays(F,E,s,t)⟫

section Frontiers
variable (top : Topology (M := M) X τ) (arena : Arena (M := M) X τ S F E r)
    (levels : Levels (M := M) w τ S F E r T)

include Z top arena levels in
theorem open_union {i} (hi : M.mem i w) :
    ∃ D, M.mem D τ ∧ ∀ x, M.mem x D ↔ AtLevel (M := M) T F i x := by
  obtain ⟨L,hL⟩ := levels.value i hi
  obtainₛ B,hB := ⟪U ∈ τ | ∃ s ∈ L, ∀ x, x ∈ U ↔ entry_sat_l(s,x,F)⟫
  obtain ⟨D,hD,un⟩ := top.2 B (fun U hU => ((hB U).mp hU).1)
  refine ⟨D,hD,?_⟩
  intro x
  constructor
  · intro xd
    obtain ⟨U,ub,xu⟩ := (un x (top.1.2.1 D hD x xd)).mp xd
    obtain ⟨_,s,hs,read⟩ := (hB U).mp ub
    exact ⟨L,hL,s,hs,(read x).mp xu⟩
  · rintro ⟨K,hK,s,hs,sx⟩
    obtain rfl := levels.single _ _ _ hL hK
    obtain ⟨U,hu,_,read⟩ := arena.2.2.1 s ((levels.frontier _ _ hL).1 s hs)
    have xu := (read x).mpr sx
    exact (un x (top.1.2.1 U hu x xu)).mpr ⟨U,(hB U).mpr ⟨hu,s,hs,read⟩,xu⟩

include Z top arena levels in
theorem sequence_exists :
    ∃ H, DenseSequence (M := M) w τ H ∧
      ∀ y, ResidualPoint (M := M) w τ H y → ∀ i, M.mem i w → AtLevel (M := M) T F i y := by
  obtainₛ H,hH,read := ⟪i ∈ w ↦ D ∈ τ | D ∈ τ ∧ ∀ y, y ∈ D ↔ AtLevel(T,F,i,y)⟫ using I
  case total => exact fun i hi => open_union Z top arena levels hi
  case unique => exact fun _ _ _ _ h k => Z.1.eq_of_same_members _ _ fun y => (h.2 y).trans (k.2 y).symm
  refine ⟨H,⟨fn0_of_function_l (ZF.modelsKP Z) hH,?_⟩,?_⟩
  · intro i hi D _ id U hU a ha
    obtain ⟨L,hL⟩ := levels.value i hi
    obtain ⟨y,hy,s,hs,sy⟩ := (levels.frontier _ _ hL).2.2 U hU a ha
    exact ⟨y,hy,(((read i D).mp id).2.2 y).mpr ⟨L,hL,s,hs,sy⟩⟩
  · intro y res i hi
    obtain ⟨D,hD,id⟩ := hH.2.2 i hi
    exact (((read i D).mp id).2.2 y).mp (res i hi D hD id)

include Z levels in
theorem thread_exists (hits : ∀ i, M.mem i w → AtLevel (M := M) T F i x) :
    ∃ g, Thread (M := M) w S F E r x g := by
  obtainₛ g,fn,read := ⟪i ∈ w ↦ s ∈ S | s ∈ S ∧ entry_sat_l(s,x,F) ∧
    ∃ L, entry_sat_l(i,L,T) ∧ s ∈ L⟫ using I
  case total =>
    intro i hi
    obtain ⟨L,hL,s,hs,sx⟩ := hits i hi
    exact ⟨s,(levels.frontier _ _ hL).1 s hs,sx,L,hL,hs⟩
  case unique =>
    rintro i _ s t ⟨_,sx,L,hL,hs⟩ ⟨_,tx,K,hK,ht⟩
    obtain rfl := levels.single i _ _ hL hK
    exact (levels.frontier _ _ hL).2.1 s hs t ht x sx tx
  refine ⟨g,fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_,?_⟩
  · intro e he empty
    obtain ⟨s,_,es⟩ := fn.2.2 e he
    obtain ⟨_,_,_,L,hL,hs⟩ := (read e s).mp es
    exact (levels.start e empty L hL s hs) ▸ es
  · exact fun i _ s is' => ((read i s).mp is').2.2.1
  · intro i _ j _ ij s t is' jt
    obtain ⟨_,_,sx,L,hL,hs⟩ := (read i s).mp is'
    obtain ⟨_,_,tx,K,hK,ht⟩ := (read j t).mp jt
    obtain ⟨a,ha,at'⟩ := levels.next i j L K ij hL hK t ht
    obtain rfl := (levels.frontier _ _ hL).2.1 s hs a ha x sx (at'.2 x tx)
    exact at'

end Frontiers

/-- Every legal run through x must classify f(x) correctly. There need
not be any such run for a non-residual x. -/
set_predicate Responses / responses_m (w R A X τ f) in M using Z :=
  ⟪∃ S F E r, Arena(X,τ,S,F,E,r) ∧
    ∃ U ∈ τ, ∀ x ∈ X, ∀ g, Thread(w,S,F,E,r,x,g) →
      (x ∈ U ↔ ∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ y ∈ A)⟫

theorem certificate (C : M.Models ZFC) (hw : M.IsOmega w)
    (top : Topology (M := M) X τ) (response : Responses (M := M) w R A X τ f) :
    ∃ H, BaireCertificate (M := M) w R A X τ f H := by
  obtain ⟨s,F',e,r',a,U,hU,h⟩ := response
  obtain ⟨T',lv⟩ := levels_exists C top a hw
  obtain ⟨H,dense,hits⟩ := sequence_exists (ZFC.models_zf_l C) top a lv
  refine ⟨H,dense,U,hU,?_⟩
  intro y hy res
  obtain ⟨g,path⟩ := thread_exists (ZFC.models_zf_l C) lv (hits y res)
  exact h y hy g path

/-- This sufficiency direction is the one needed for the collapse. -/
theorem ub_of_responses (C : M.Models ZFC) (hw : M.IsOmega w)
    (win : ∀ X' τ' f', Topology (M := M) X' τ' → Continuous (M := M) w R X' τ' f' →
      (∃ x', M.mem x' X') → Responses (M := M) w R A X' τ' f') :
    UniversalBaire (M := M) w R A := by
  intro X' τ' f' top cont
  by_cases ne : ∃ x', M.mem x' X'
  · exact certificate C hw top (win X' τ' f' top cont ne)
  · exact empty_baire (ZFC.models_zf_l C) w R A f' top ne

end UltimateL.Intro.WeakCollapse
