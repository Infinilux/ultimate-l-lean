import UltimateL_PathReading

/-! # Extend residual sets from an open subspace -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

variable {X T V τ ω H : M.Domain} (top : Topology (M := M) X T) (hv : M.mem V T)

include C top hv in
theorem restrict_open :
    ∃ τ, Restricted (M := M) T V τ ∧ Topology (M := M) V τ := by
  have zf := Z
  obtainₛ τ,h := ⟪U ∈ T | U ⊆ V⟫
  have vx := top.1.2.1 V hv
  refine ⟨τ,h,⟨(h V).mpr ⟨hv,fun _ h => h⟩,fun U hu => ((h U).mp hu).2,?_⟩,?_⟩
  · intro U hu A ha
    obtain ⟨ut,uv⟩ := (h U).mp hu
    obtain ⟨B,hb,inter⟩ := top.1.2.2 U ut A ((h A).mp ha).1
    exact ⟨B,(h B).mpr ⟨hb,fun x hx => uv x (((inter x (top.1.2.1 B hb x hx)).mp hx).1)⟩,
      fun x hx => inter x (vx x hx)⟩
  · intro S sub
    obtain ⟨B,hb,un⟩ := top.2 S fun U hu => ((h U).mp (sub U hu)).1
    refine ⟨B,(h B).mpr ⟨hb,?_⟩,fun x hx => un x (vx x hx)⟩
    intro x hx
    obtain ⟨U,hu,xu⟩ := (un x (top.1.2.1 B hb x hx)).mp hx
    exact ((h U).mp (sub U hu)).2 x xu

set_predicate Enlarged / enlarged_m (T V H n x) in M :=
  ⟪∃ U ∈ T, x ∈ U ∧ ∀ y ∈ U, y ∈ V → ∃ D, entry_sat_l(n,D,H) ∧ y ∈ D⟫

include C top hv in
theorem lift_residual (rest : Restricted (M := M) T V τ) (seq : DenseSequence (M := M) ω τ H) :
    ∃ F, DenseSequence (M := M) ω T F ∧ ∀ x, M.mem x V →
      ResidualPoint (M := M) ω T F x → ResidualPoint (M := M) ω τ H x := by
  have zf := Z
  obtainₛ F,fn,law := ⟪n ∈ ω ↦ B ∈ T | B ∈ T ∧ ∀ x, x ∈ B ↔ Enlarged(T,V,H,n,x)⟫ using I
  case total =>
    intro n _
    obtainₛ S,sub := ⟪U ∈ T | ∀ y ∈ U, y ∈ V → ∃ D, entry_sat_l(n,D,H) ∧ y ∈ D⟫
    obtain ⟨B,hb,un⟩ := top.2 S (fun U hu => ((sub U).mp hu).1)
    refine ⟨B,hb,fun x => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨U,hu,xu⟩ := (un x (top.1.2.1 B hb x hx)).mp hx
      have d := (sub U).mp hu
      exact ⟨U,d.1,xu,d.2⟩
    · rintro ⟨U,hu,xu,d⟩
      exact (un x (top.1.2.1 U hu x xu)).mpr ⟨U,(sub U).mpr ⟨hu,d⟩,xu⟩
  case unique =>
    exact fun _ _ _ _ h k => Z.1.eq_of_same_members _ _ fun x => (h.2 x).trans (k.2 x).symm
  refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_⟩
  · intro n hn B _ nb U hu x hx
    have eq := ((law n B).mp nb).2.2
    by_cases meet : ∃ y, M.mem y U ∧ M.mem y V
    · obtain ⟨y,yu,yv⟩ := meet
      obtain ⟨O,ho,both⟩ := top.1.2.2 U hu V hv
      have sub z hz := (both z (top.1.2.1 O ho z hz)).mp hz
      have yo := (both y (top.1.2.1 U hu y yu)).mpr ⟨yu,yv⟩
      obtain ⟨D,hd,nd⟩ := seq.1.2.1 n hn
      obtain ⟨z,zo,zd⟩ := seq.2 n hn D hd nd O
        ((rest O).mpr ⟨ho,fun z hz => (sub z hz).2⟩) y yo
      exact ⟨z,(sub z zo).1,(eq z).mpr ⟨D,((rest D).mp hd).1,zd,fun _ h _ => ⟨D,nd,h⟩⟩⟩
    · exact ⟨x,hx,(eq x).mpr ⟨U,hu,hx,fun y hy yv => (meet ⟨y,hy,yv⟩).elim⟩⟩
  · intro x xv res n hn D _ nd
    obtain ⟨B,hb,nb⟩ := fn.2.2 n hn
    obtain ⟨U,_,xu,d⟩ := (((law _ _).mp nb).2.2 x).mp (res n hn B hb nb)
    obtain ⟨A,na,xa⟩ := d x xu xv
    exact ((fn0_function_l (ZF.modelsKP Z) seq.1).1.2 n A D na nd) ▸ xa

end UltimateL.Intro.WeakCollapse
