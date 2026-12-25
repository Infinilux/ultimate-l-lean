import UltimateL_WoodinIssue30LadderCompare
import UltimateL_WoodinIssue30CompareSigned
/-!
# Moving the query inside the same signed window

A factor real need not be a checked ground real. The underlying five
parameters, position bound, and chosen success set remain fixed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)


theorem retarget {O : Structure.{0}} (a : Packet O) (n U : O.Domain)
    (L : List Request) {b : Bool} (sat : Formula.satisfies (a.row n U) (ask ψ L b))
    (y : O.Domain) :
    ∃ c, Formula.satisfies (({a with y := y}).row n U) (ask ψ L c) := by
  obtain ⟨words,E,layer,_⟩ := (ask_sat ψ L b _).mp sat
  by_cases h : O.mem y E
  · exact ⟨true,(ask_sat ψ L true _).mpr ⟨words,E,layer,⟨fun _ => rfl,fun _ => h⟩⟩⟩
  · exact ⟨false,(ask_sat ψ L false _).mpr ⟨words,E,layer,
      ⟨fun t => False.elim (h t),fun t => Bool.false_ne_true t |>.elim⟩⟩⟩

set_option maxHeartbeats 2200000 in
theorem compare_factor_real {O : Structure.{0}} (zo : O.Models ZF)
    (nw : F.W.IsOmega F.n)
    (d : FullMap O F.N) (i : F.W.Domain → O.Domain) (U : O.Domain)
    (base : ∀ a, d.map (i a) = F.u.map a) (eqQ : d.map U = F.v.map F.Q)
    (L : List Request)
    (works : ∀ A : Diagram, Admits A L → Input ψ A → FiniteShell.Output ψ A)
    {y : O.Domain} {z : F.K.Domain} (eq : d.map y = F.v.map z)
    (b : Bool) (sat : Formula.satisfies (({q.map i with y := y}).row (i F.n) U) (ask ψ L b)) :
    (issue30VirtualReadSchema ψ).denote (image_env_l F.j (args5 q)) z ↔ b = true := by
  obtain ⟨D,e,m,ext,laws,old,h,hit⟩ := unpack zo ψ L b _ sat
  have h' : same ((q.map i).row (i F.n) U) (image_env_l e.map m) :=
    Fin.cases (h 0) (Fin.cases (h 1) (Fin.cases (h 2) (Fin.cases (h 3)
      (Fin.cases (h 4) (Fin.cases (h 5) (Fin.cases (h 6) (Fin.cases (h 7)
        (fun t => t.elim0))))))))
  have eqrow : image_env_l d.map ((q.map i).row (i F.n) U) =
      (q.map F.u.map).row (F.u.map F.n) (F.v.map F.Q) := by
    have co : d.map ∘ i = F.u.map := funext base
    rw [Packet.image_row,eqQ,base F.n,Packet.comp,co]
  have matchRow : same ((q.map F.u.map).row (F.u.map F.n) (F.v.map F.Q))
      (image_env_l (e.composed d).map m) := by
    rw [←eqrow]
    exact fun j => congrArg d.map (h' j)
  obtain ⟨B,sp⟩ := ZF.fseq_space_exists_l (kp_pair_l kW) zW nw F.n
  obtain ⟨X,tr,sw,st,sb⟩ := issue30_large_support zW F.n q.tree q.β
  let a : Env F.W 9 := ⟨fun i => [F.n,B,q.tree,q.p,q.x,q.f,q.g,q.β,X].get i,fun _ => q.tree⟩
  let A : Diagram := ⟨D,F.W,F.K,F.N,e.composed d,F.u,F.v,F.j,m,a,F.Q,F.J⟩
  have adm : Admits A L := ⟨fun s sh ax => ⟨laws s sh ax,zW.2 s ax,zN.2 s ax⟩,
    fun s _ ax => F.ck.2 s ax,fun φ _ cl => F.elem φ cl⟩
  have good : Input ψ A := by
    refine ⟨ext,zW.1,zK.1,zN.1,old,(fromGround_sat_l zW a).mpr ⟨nw,sp,tr,sw,st,sb⟩,
      (actual_sat_l zK A.reals).mpr F.actual,matchRow 2,(matchRow 1).symm,?_,
      (functionGraph_sat_l zN A.graph).mpr F.fn,
      fun z _ => (represents_sat_l zN (A.entry z)).mpr (F.graph z)⟩
    exact Fin.cases (matchRow 3).symm (Fin.cases (matchRow 4).symm (Fin.cases (matchRow 5).symm
      (Fin.cases (matchRow 6).symm (Fin.cases (matchRow 7).symm (fun i => i.elim0)))))
  obtain ⟨δ,Y,_,id,out⟩ := works A adm good
  obtain ⟨_,_,_,_,_,read⟩ := (returned_sat_l ψ zK (A.result δ Y)).mp out

  have fixed : F.v.map Y = d.map (e.map (m.bound 9)) := id
  rw [shuffle]
  apply (denote_read ψ {q.map F.j with y := z} zK).trans
  apply (read z).trans
  apply F.v.mem.symm.trans
  change F.N.mem (F.v.map z) (F.v.map Y) ↔ b = true
  rw [fixed,←eq]
  exact d.mem.trans hit

end TwinGround
#print axioms TwinGround.retarget
#print axioms TwinGround.compare_factor_real
end UltimateL.Intro.WeakCollapse.Steel66
