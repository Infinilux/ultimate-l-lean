import UltimateL_WoodinIssue30IssuedPosition
/-!
# One bit through the actual factor

The argument uses the full image of the reflected success set. The query
is fixed by the two embeddings *because* the factor graph is internally
represented, also in nonstandard models of arithmetic.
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
open Symmetric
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
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)
  (nw : F.W.IsOmega F.n) (real : Fn0_d (M:=F.W) F.n F.n q.y)

include nw real in
theorem query_fixed :
    F.u.map q.y = F.v.map (F.j q.y) := by
  have common := issue30_common_naturals zW zK zN F.u F.v F.elem nw F.fn
    (fun i _ => F.graph i)
  have fy := fn0_function_l kW real
  exact issue30_common_relation zW zK zN F.u F.v F.elem nw common
    ⟨fy.1.1,fun _ _ edge => ⟨fy.input_mem_of_pairMember edge,fy.output_mem_of_pairMember edge⟩⟩

variable (L : List Request)
  (works : ∀ A : Diagram, Admits A L → Input ψ A → FiniteShell.Output ψ A)
  {D : Structure.{0}} (d : FullMap D F.N) (m : Env D 10)

include nw real works in
set_option maxHeartbeats 2600000 in
theorem compare_packet (ext : Extensional D) (laws : Respects D L)
    (old : Formula.satisfies m (fromLeft_m ψ))
    (h : same ((q.map F.u.map).row (F.u.map F.n) (F.v.map F.Q)) (image_env_l d.map m)) :
    q.issued zW ψ ∧
    (q.read zW ψ ↔ F.N.mem (F.u.map q.y) (d.map (m.bound 9))) := by
  obtain ⟨B,sp⟩ := ZF.fseq_space_exists_l (kp_pair_l kW) zW nw F.n
  obtain ⟨X,tr,sw,st,sb⟩ := issue30_large_support zW F.n q.tree q.β
  let a : Env F.W 9 := ⟨fun i => [F.n,B,q.tree,q.p,q.x,q.f,q.g,q.β,X].get i,fun _ => q.tree⟩
  let A : Diagram := ⟨D,F.W,F.K,F.N,d,F.u,F.v,F.j,m,a,F.Q,F.J⟩
  have adm : Admits A L := ⟨fun s sh ax => ⟨laws s sh ax,zW.2 s ax,zN.2 s ax⟩,
    fun s _ ax => F.ck.2 s ax,fun φ _ cl => F.elem φ cl⟩
  have good : Input ψ A := by
    refine ⟨ext,zW.1,zK.1,zN.1,old,(fromGround_sat_l zW a).mpr ⟨nw,sp,tr,sw,st,sb⟩,
      (actual_sat_l zK A.reals).mpr F.actual,h 2,(h 1).symm,?_,
      (functionGraph_sat_l zN A.graph).mpr F.fn,
      fun z _ => (represents_sat_l zN (A.entry z)).mpr (F.graph z)⟩
    exact Fin.cases (h 3).symm (Fin.cases (h 4).symm (Fin.cases (h 5).symm
      (Fin.cases (h 6).symm (Fin.cases (h 7).symm (fun i => i.elim0)))))
  obtain ⟨δ,Y,_,id,out⟩ := works A adm good
  obtain ⟨od,le,win,_,_,read⟩ := (returned_sat_l ψ zK (A.result δ Y)).mp out
  refine ⟨(q.issued_elem ψ zW zK F.elem).mpr ⟨δ,Y,od,le,win⟩,?_⟩
  have eq : F.v.map Y = d.map (m.bound 9) := id
  rw [F.query_fixed q nw real,←eq,F.v.mem]
  exact (q.read_elem ψ zW zK F.elem).trans (read (F.j q.y))

end TwinGround
#print axioms TwinGround.query_fixed
#print axioms TwinGround.compare_packet
end UltimateL.Intro.WeakCollapse.Steel66
