import UltimateL_WoodinIssue30ShellSyntax
/-!
# Issue 30: simultaneous compactness for the actual small shell

The product uses the same parameters, same ground sets of reals,
same diagram and same represented map on all observations.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

open Relative
variable {ι : Type} (U : Ultra ι) (A : ι → Diagram)
local_alias "M" => fun i => (A i).M
local_alias "W" => fun i => (A i).W
local_alias "K" => fun i => (A i).K
local_alias "N" => fun i => (A i).N


abbrev joinDiagram : Diagram where
  M := U.product M
  W := U.product W
  K := U.product K
  N := U.product N
  d := U.productFull (fun i => (A i).d)
  u := U.productFull (fun i => (A i).u)
  v := U.productFull (fun i => (A i).v)
  j := U.liftMap (fun i => (A i).j)
  m := U.joint M (fun i => (A i).m)
  a := U.joint W (fun i => (A i).a)
  Q := U.give K (fun i => (A i).Q)
  J := U.give N (fun i => (A i).J)

local_alias "D" => joinDiagram U A

theorem join_reals : D.reals = U.joint K (fun i => (A i).reals) := by
  unfold Diagram.reals Ultra.joint
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))),rfl⟩

theorem join_arg (z : Ultra.Row W) :
    D.arg (U.give W z) = U.joint W (fun i => (A i).arg (z i)) := by
  unfold Diagram.arg Ultra.joint
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))),rfl⟩

theorem join_entry (z : Ultra.Row W) :
    D.entry (U.give W z) = U.joint N (fun i => (A i).entry (z i)) := by
  unfold Diagram.entry Ultra.joint
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))),rfl⟩

theorem join_result (a b : Ultra.Row K) :
    D.result (U.give K a) (U.give K b) = U.joint K (fun i => (A i).result (a i) (b i)) := by
  unfold Diagram.result Ultra.joint
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))),rfl⟩

variable (ψ : Rt_form_m 4)

theorem join_input (ok : ∀ i, Input ψ (A i)) : Input ψ D := by
  refine ⟨U.product_ext M (fun i => (ok i).mext),U.product_ext W (fun i => (ok i).wext),
    U.product_ext K (fun i => (ok i).kext),U.product_ext N (fun i => (ok i).next),
    (U.los M (fromLeft_m ψ) (fun i => (A i).m)).mpr (U.all (fun i => (ok i).left)),
    (U.los W fromGround_m (fun i => (A i).a)).mpr (U.all (fun i => (ok i).ground)),?_,?_,?_,?_,
    (U.los N functionGraph_m (fun i => (A i).graph)).mpr (U.all (fun i => (ok i).fn)),?_⟩
  · rw [join_reals,U.los]
    exact U.all (fun i => (ok i).actual)
  · exact (U.give_eq N).mpr (U.all (fun i => (ok i).common))
  · exact (U.give_eq N).mpr (U.all (fun i => (ok i).tree))
  · intro t
    exact (U.give_eq N).mpr (U.all (fun i => (ok i).param t))
  · intro z
    obtain ⟨t,rfl⟩ := U.rep W z
    rw [join_arg,join_entry,U.los,U.los]
    exact fun h => U.mono h (fun i hi => (ok i).represented (t i) hi)

theorem join_output (hit : Output ψ D) : ∃ i, Output ψ (A i) := by
  obtain ⟨a,b,eq,same,done⟩ := hit
  obtain ⟨x,rfl⟩ := U.rep K a
  obtain ⟨y,rfl⟩ := U.rep K b
  have t : U.large (fun i => (A i).d.map ((A i).m.bound 8) = (A i).v.map (x i)) :=
    (U.give_eq N).mp eq
  have r : U.large (fun i => (A i).v.map (y i) = (A i).d.map ((A i).m.bound 9)) :=
    (U.give_eq N).mp same
  rw [join_result,U.los] at done
  obtain ⟨i,ea,eb,h⟩ := U.witness (U.meet t (U.meet r done))
  exact ⟨i,x i,y i,ea,eb,h⟩

set_option maxHeartbeats 1900000 in
theorem finite_comparison :
    ∃ L : List Request, ∀ A : Diagram, Admits A L → Input ψ A → Output ψ A := by
  apply Classical.byContradiction
  intro no
  have bad (L : List Request) : ∃ A : Diagram, Admits A L ∧ Input ψ A ∧ ¬ Output ψ A := by
    apply Classical.byContradiction
    intro impossible
    exact no ⟨L,fun A laws ok => Classical.byContradiction (fun n => impossible ⟨A,laws,ok,n⟩)⟩
  obtain ⟨A,fail⟩ := Classical.axiomOfChoice bad
  obtain ⟨U,fine⟩ := fine_lists Request
  have ok i := (fail i).2.1
  have main := join_input U A ψ ok
  have Z := U.models (fun i => (A i).M) ZF (fun i => (ok i).mext)
    (fun s hs => U.mono (fine (.law s)) (fun i h => ((fail i).1.1 s h hs).1))
  have ZW := U.models (fun i => (A i).W) ZF (fun i => (ok i).wext)
    (fun s hs => U.mono (fine (.law s)) (fun i h => ((fail i).1.1 s h hs).2.1))
  have ZN := U.models (fun i => (A i).N) ZF (fun i => (ok i).next)
    (fun s hs => U.mono (fine (.law s)) (fun i h => ((fail i).1.1 s h hs).2.2))
  have C := U.models (fun i => (A i).K) ZFC (fun i => (ok i).kext)
    (fun s hs => U.mono (fine (.law s)) (fun i h => (fail i).1.2.1 s h hs))
  have el : Elementary (joinDiagram U A).j := by
    apply U.elementary (M:=fun i => (A i).W) (N:=fun i => (A i).K) (fun i => (A i).j)
    intro n φ hc
    exact U.mono (fine (.preserves n φ)) (fun i h => (fail i).1.2.2 φ h hc)
  obtain ⟨i,hit⟩ := join_output U A ψ (unrestricted ψ _ Z ZW C ZN el main)
  exact (fail i).2.2 hit

#print axioms finite_comparison
#print axioms join_input
#print axioms join_output
end UltimateL.Intro.WeakCollapse.FiniteShell
