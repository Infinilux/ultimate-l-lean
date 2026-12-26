import ColumnZhuJointForce
import ColumnZhuStableMinRead
import UBDerivedPureCheckedMem
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem zhu_stable_force_truth (φ:Formula 1 4) (cl:φ.FreeClosed)
    {P L b p τ a β E:M.Domain}(O:Cond_order_d M P L P)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(pg:G p)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀c,Gval_d M P L P G c (e.map c))
    {u:(extension_l M Z P L P G).Domain}(uv:Qval_d M P L P G τ u)
    (stable:ZhuStableForce φ P L b p τ a β E):
    Formula.satisfies (⟨fun i=>[e.map β,e.map E,e.map a,u].get i,fun _=>e.map P⟩:
      Env (extension_l M Z P L P G) 4) φ:=by
  obtain ⟨q,c,v,qc,cc,vc,force⟩:=stable
  let ρ:Env M 4:=⟨fun i=>[q,c,v,τ].get i,fun _=>P⟩
  let η:Env (extension_l M Z P L P G) 4:=⟨fun i=>[e.map β,e.map E,e.map a,u].get i,fun _=>e.map P⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=
    Fin.cases (vp_checked_value Z O gen bg e ground qc)
      (Fin.cases (vp_checked_value Z O gen bg e ground cc)
        (Fin.cases (vp_checked_value Z O gen bg e ground vc)
          (Fin.cases uv (fun i=>i.elim0)))) i
  exact (forcing_closed_truth_l Z O gen φ cl ρ η vals).mp ⟨p,pg,force⟩

include Z in
/-- The check-name shell does not change the whole forced trace. For
each condition below p give a joint genuine generic and literal
checked values with the entire trace formula true. -/
theorem zhu_stable_force_from_joint (φ:Formula 1 4) (cl:φ.FreeClosed)
    {P L b p τ a β E:M.Domain}(O:Cond_order_d M P L P)
    (bp:M.mem b P)(pp:M.mem p P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (nt:Name_d M P τ)
    (supply:∀q,Below_d M P L P q p→∃G:M.Domain→Prop,
      ∃ _gen:Generic_d M P L P G,G q∧
      ∃e:FullMap M (extension_l M Z P L P G),
        (∀x,Gval_d M P L P G x (e.map x))∧
        ∃u,Qval_d M P L P G τ u∧Formula.satisfies
          (⟨fun i=>[e.map β,e.map E,e.map a,u].get i,fun _=>e.map P⟩:
            Env (extension_l M Z P L P G) 4) φ):
    ZhuStableForce φ P L b p τ a β E:=by
  obtain ⟨nb,nbc,nbn,_⟩:=zf_check_l M Z bp β
  obtain ⟨ne,nec,nen,_⟩:=zf_check_l M Z bp E
  obtain ⟨na,nac,nan,_⟩:=zf_check_l M Z bp a
  let ρ:Env M 4:=⟨fun i=>[nb,ne,na,τ].get i,fun _=>P⟩
  have names i:Name_d M P (ρ.bound i):=Fin.cases nbn
    (Fin.cases nen (Fin.cases nan (Fin.cases nt (fun i=>i.elim0)))) i
  refine ⟨nb,ne,na,nbc,nec,nac,?_⟩
  apply zhu_force_from_joint_supply Z O pp φ cl ρ names
  intro q qp
  obtain ⟨G,gen,qg,e,ground,u,uv,ok⟩:=supply q qp
  have bg:=gen.upward q b qg bp (top q qp.1)
  let η:Env (extension_l M Z P L P G) 4:=⟨fun i=>[e.map β,e.map E,e.map a,u].get i,fun _=>e.map P⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=
    Fin.cases (vp_checked_value Z O gen bg e ground nbc)
      (Fin.cases (vp_checked_value Z O gen bg e ground nec)
        (Fin.cases (vp_checked_value Z O gen bg e ground nac)
          (Fin.cases uv (fun i=>i.elim0)))) i
  exact ⟨G,gen,qg,η,vals,ok⟩

include Z in
theorem zhu_stable_force_unique (φ:Formula 1 4) (cl:φ.FreeClosed)
    {P L b p τ a β E B:M.Domain}(O:Cond_order_d M P L P)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(pg:G p)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀c,Gval_d M P L P G c (e.map c))
    {u:(extension_l M Z P L P G).Domain}(uv:Qval_d M P L P G τ u)
    (functional:∀X Y:(extension_l M Z P L P G).Domain,
      Formula.satisfies (⟨fun i=>[e.map β,X,e.map a,u].get i,fun _=>e.map P⟩:
        Env (extension_l M Z P L P G) 4) φ→
      Formula.satisfies (⟨fun i=>[e.map β,Y,e.map a,u].get i,fun _=>e.map P⟩:
        Env (extension_l M Z P L P G) 4) φ→X=Y)
    (first:ZhuStableForce φ P L b p τ a β E)(second:ZhuStableForce φ P L b p τ a β B):E=B:=
  e.inj (functional _ _
    (zhu_stable_force_truth Z φ cl O gen bg pg e ground uv first)
    (zhu_stable_force_truth Z φ cl O gen bg pg e ground uv second))

#print axioms zhu_stable_force_truth
#print axioms zhu_stable_force_from_joint
#print axioms zhu_stable_force_unique
end UltimateL.RouteCol
