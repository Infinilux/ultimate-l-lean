import ColumnZhuGTGLowPins
import ColumnZhuGTGTargetSign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

theorem zhu_gtg_capture_fields {w η C A D P R H:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(high:ZhuHighRankPair CM S D)
    (B:ZhuLowBackground CM high.old P R H)
    {n:Nat}(a:Fin n→M.Domain)(ad:∀i,M.mem (a i) D)(ax:∀i,M.mem (a i) S.X):
    ∃b:Fin n→(ZhuBgModel CM B).Domain,
      ∃c:Fin n→(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain,
      (∀i,Rd_entry_d (a i) (b i).val S.F0)∧∀i,Rd_entry_d (a i) (c i).val S.FU:=by
  have left i:∃u,M.mem u high.old∧Rd_entry_d (a i) u S.F0:=by
    obtain ⟨u,_,e⟩:=S.F0iso.function.2.1 _ (ax i)
    exact ⟨u,(S.F0iso.member _ _ u _ e high.oldEdge).mp (ad i),e⟩
  have right i:∃u,M.mem u high.moved∧Rd_entry_d (a i) u S.FU:=by
    obtain ⟨u,_,e⟩:=S.FUiso.function.2.1 _ (S.XE _ (ax i))
    exact ⟨u,(S.FUiso.member _ _ u _ e high.movedEdge).mp (ad i),e⟩
  exact ⟨fun i=>⟨(left i).choose,(left i).choose_spec.1⟩,
    fun i=>⟨(right i).choose,(right i).choose_spec.1⟩,fun i=>(left i).choose_spec.2,fun i=>(right i).choose_spec.2⟩

theorem zhu_gtg_tuple_reflect {N O:Structure.{0}}(NZ:N.Models ZF)(OZ:O.Models ZF)(e:FullMap N O)
    {n:Nat}{v:Fin (n+1)→N.Domain}{p:N.Domain}
    (pack:Rt_tuple_d (fun i=>e.map (v i)) (e.map p)):Rt_tuple_d v p:=by
  induction n generalizing p with
  | zero=>exact e.inj pack
  | succ n ih=>
    obtain ⟨t,pair,pk⟩:=pack
    obtain ⟨a,b,ab,bb⟩:=image_kpair_pull_l (ZF.modelsKP NZ) OZ.1 e.map e.inj e.full pair
    -- image_kpair_pull supplies both literal preimage components
    obtain ⟨ae,be⟩:=kpair_injective_l O (image_kpair_l e.map e.full ab) pair
    have a0:a=v 0:=e.inj ae
    subst a
    exact ⟨b,ab,ih (be.symm▸pk)⟩

noncomputable def zhuGTGPackFormula (n:Nat):Formula 1 (n+2):=
  rt_tuple0_m (fun i:Fin (n+1)=>.bound ⟨i.val,by omega⟩) (.bound ⟨n+1,by omega⟩)
theorem zhuGTGPackFormula_closed (n:Nat):(zhuGTGPackFormula n).FreeClosed:=
  rt_tuple0_closed_l _ _ (fun _=>rfl) rfl

theorem zhuGTGPackFormula_read {N:Structure.{0}}(NZ:N.Models ZF)
    {n:Nat}(a:Fin (n+1)→N.Domain)(p:N.Domain):
    Formula.satisfies (⟨Fin.lastCases p a,fun _=>p⟩:Env N (n+2)) (zhuGTGPackFormula n)↔Rt_tuple_d a p:=by
  rw [zhuGTGPackFormula,rt_tuple0_sat_l NZ.1]
  have ar:(fun i:Fin (n+1)=>(.bound ⟨i.val,by omega⟩:Term (n+2)).eval
      (⟨Fin.lastCases p a,fun _=>p⟩:Env N (n+2)))=a:=by
    funext i
    change Fin.lastCases p a i.castSucc=a i
    rw [Fin.lastCases_castSucc]
  have pr:(.bound ⟨n+1,by omega⟩:Term (n+2)).eval
      (⟨Fin.lastCases p a,fun _=>p⟩:Env N (n+2))=p:=by
    change Fin.lastCases p a (Fin.last (n+1))=p
    rw [Fin.lastCases_last]
  rw [ar,pr]

/-- Every literal native tuple in the true original high rank is
read in both captured ranks using exactly the marked coordinate
rows. The actual old common-H extension retains its old tuple. -/
theorem zhu_gtg_captured_tuple {w η C A D P R H:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (dt:M.TransitiveSet D)(high:ZhuHighRankPair CM S D)
    (B:ZhuLowBackground CM high.old P R H)(dn:Nonempty {x // M.mem x D})
    (DZ:(rt_model_l D dn).Models ZF)
    {n:Nat}{a:Fin (n+1)→(rt_model_l D dn).Domain}{p:(rt_model_l D dn).Domain}
    (pack:Rt_tuple_d a p)
    {b:Fin (n+1)→(ZhuBgModel CM B).Domain}{b0:(ZhuBgModel CM B).Domain}
    {c:Fin (n+1)→(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain}
    {c0:(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain}
    (ab:∀i,Rd_entry_d (a i).val (b i).val S.F0)(pb:Rd_entry_d p.val b0.val S.F0)
    (ac:∀i,Rd_entry_d (a i).val (c i).val S.FU)(pc:Rd_entry_d p.val c0.val S.FU):
    Rt_tuple_d b b0∧Rt_tuple_d c c0:=by
  let bn:Nonempty {x // M.mem x high.old}:=⟨⟨w,high.oldw⟩⟩
  let cn:Nonempty {x // M.mem x high.moved}:=⟨⟨w,high.movedw⟩⟩
  let ρ:Env (rt_model_l D dn) (n+2):=⟨Fin.lastCases p a,fun _=>p⟩
  let τ:Env (rt_model_l high.old bn) (n+2):=⟨Fin.lastCases b0 b,fun _=>b0⟩
  let ζ:Env (rt_model_l high.moved cn) (n+2):=⟨Fin.lastCases c0 c,fun _=>c0⟩
  have qa:Formula.satisfies ρ (zhuGTGPackFormula n):=(zhuGTGPackFormula_read DZ a p).mpr pack
  have e0:∀i,Rd_entry_d (ρ.bound i).val (τ.bound i).val S.F0:=by
    intro i; induction i using Fin.lastCases with
    | last=>
      change Rd_entry_d (Fin.lastCases p a (Fin.last (n+1)) : (rt_model_l D dn).Domain).val (Fin.lastCases b0 b (Fin.last (n+1)) : (ZhuBgModel CM B).Domain).val S.F0
      rw [Fin.lastCases_last,Fin.lastCases_last];exact pb
    | cast j=>
      change Rd_entry_d (Fin.lastCases p a j.castSucc : (rt_model_l D dn).Domain).val (Fin.lastCases b0 b j.castSucc : (ZhuBgModel CM B).Domain).val S.F0
      rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc];exact ab j
  have e1:∀i,Rd_entry_d (ρ.bound i).val (ζ.bound i).val S.FU:=by
    intro i; induction i using Fin.lastCases with
    | last=>
      change Rd_entry_d (Fin.lastCases p a (Fin.last (n+1)) : (rt_model_l D dn).Domain).val (Fin.lastCases c0 c (Fin.last (n+1)) : (rt_model_l high.moved cn).Domain).val S.FU
      rw [Fin.lastCases_last,Fin.lastCases_last];exact pc
    | cast j=>
      change Rd_entry_d (Fin.lastCases p a j.castSucc : (rt_model_l D dn).Domain).val (Fin.lastCases c0 c j.castSucc : (rt_model_l high.moved cn).Domain).val S.FU
      rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc];exact ac j
  have tr:=ZF.h_transitive_l I Z S.hereditary
  have old:Formula.satisfies τ (zhuGTGPackFormula n):=
    (zhu_actual_ground_rank_truth CM hw tr S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso dt high.oldEdge dn bn
      (zhuGTGPackFormula n) (zhuGTGPackFormula_closed n) ρ τ e0).2.mp qa
  have new:Formula.satisfies ζ (zhuGTGPackFormula n):=
    (zhu_actual_eval_rank_truth CM hw tr ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩ ⟨⟨w,S.XE _ S.omegaIn⟩⟩ S.EH S.witness S.Utr
      S.FUiso dt high.movedEdge dn cn (zhuGTGPackFormula n) (zhuGTGPackFormula_closed n) ρ ζ e1).2.mp qa
  have old':Formula.satisfies (⟨τ.bound,τ.free⟩:Env (ZhuBgModel CM B) (n+2)) (zhuGTGPackFormula n):=
    (smem_formula_l I B.source bn (zhuGTGPackFormula n) τ).mp old
  exact ⟨(zhuGTGPackFormula_read (ZhuBgZF CM B) b b0).mp old',
    (zhuGTGPackFormula_read (ZFC.models_zf_l high.movedZF) c c0).mp new⟩

#print axioms zhu_gtg_capture_fields
#print axioms zhu_gtg_tuple_reflect
#print axioms zhu_gtg_captured_tuple
end UltimateL.RouteCol
