import ColumnZhuBadMarkedWitnessRead
import ColumnZhuInitialPrefixRow

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

section
variable {D Q R G : M.Domain} (B : ZhuBGValues CM D Q R G)
local_alias "N" => smdl_structure_l I (R:=B.base.T) B.base.source.1.2.1
local_alias "NZ" => ZFC.models_zf_l B.base.native
local_alias "q" => (⟨Q,B.base.qD⟩ : N.Domain)
local_alias "t" => (⟨R,B.base.rD⟩ : N.Domain)
local_alias "g" => fun p : N.Domain=>M.mem p.val G
local_alias "E" => extension_l N NZ q t q g

/-- The actual signed bad query in the high old model's genuine
extension is true of the very named literal real.  Function guard
for the real is used to exclude nonpair garbage. -/
theorem zhu_high_named_query_truth
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    {w σ a τ b p : N.Domain} {x : M.Domain}
    (xf : Fn0_d w.val w.val x) (bg : M.mem b.val G) (pg : M.mem p.val G)
    (sn : Name_d N q σ) (force : Qs_force_d φ q t σ w a τ b p)
    (named : Fn_value_d NZ Subtype.val q t q w τ g x) :
    ∃j:N.Domain→E.Domain,∃y z:E.Domain,
      (∀c,Gval_d N q t q g c (j c))∧B.base.e y=x∧
      Qval_d N q t q g τ y∧Qval_d N q t q g σ z∧
      Formula.satisfies (⟨fun i=>[z,j w,j a,y].get i,fun _=>z⟩:Env E 4) φ := by
  have gen := ((B.base.source.generic_code_l I Z.1 B.base.transitive (ZF.modelsKP NZ) q t q G).mp B.base.gset).2
  let ZE := preserves_zf_l B.base.order NZ gen
  obtain ⟨j,y,yv,ground,fn,read⟩ := named
  obtain ⟨z,zv⟩ := name_value_l (R:=t) (z:=q) (U:=g) sn
  have pin c := B.base.checks c (j c) (ground c)
  have pinw : B.base.e (j w)=w.val := pin w
  have ff := fn0_function_l (ZF.modelsKP ZE) fn
  have im := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) B.base.e B.base.inj B.base.full ff
  have fy : Fn0_d w.val w.val (B.base.e y) := pinw ▸ fn0_of_function_l (ZF.modelsKP Z) im
  have ei : Function.Injective (Subtype.val:N.Domain→M.Domain) := fun _ _ eq=>Subtype.ext eq
  have ent (m n:N.Domain) : Rd_entry_d m.val n.val x↔Rd_entry_d m.val n.val (B.base.e y) := by
    have pe := image_entry_iff_l B.base.e B.base.inj B.base.full (KP.exists_pair (ZF.modelsKP ZE)) Z.1 (j m) (j n) y
    rw [pin m,pin n] at pe
    exact (read.entry_l ei m n).trans pe
  have eq : B.base.e y=x := Z.1.eq_of_same_members _ _ fun u=>by
    constructor
    · intro uy
      obtain ⟨m,mw,n,nw,pair⟩ := fy.1 u uy
      let m0:N.Domain := ⟨m,B.base.transitive w.val w.property m mw⟩
      let n0:N.Domain := ⟨n,B.base.transitive w.val w.property n nw⟩
      obtain ⟨v,vp,vx⟩ := (ent m0 n0).mpr ⟨u,pair,uy⟩
      exact (kpair_unique_l M Z.1 vp pair) ▸ vx
    · intro ux
      obtain ⟨m,mw,n,nw,pair⟩ := xf.1 u ux
      let m0:N.Domain := ⟨m,B.base.transitive w.val w.property m mw⟩
      let n0:N.Domain := ⟨n,B.base.transitive w.val w.property n nw⟩
      obtain ⟨v,vp,vy⟩ := (ent m0 n0).mp ⟨u,pair,ux⟩
      exact (kpair_unique_l M Z.1 vp pair) ▸ vy
  have truth := (qs_truth_l NZ B.base.order gen hc bg j ground zv yv).mp ⟨p,pg,force⟩
  exact ⟨j,y,z,ground,eq,yv,zv,truth⟩
end

#print axioms zhu_high_named_query_truth
end UltimateL.RouteCol
