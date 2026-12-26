import UBEffectiveBadFormula
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def EffBadSpec (w H F N L T c Kp:M.Domain):Prop:=
  ∃v:Fin 9→M.Domain,(∀i,M.mem (v i) Kp)∧
    EffBadFields (M:=M) w H F N L T c (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)∧
    Rc_cert_d rd_iter_op_s (rd_seed_env_l (v 5)) (v 2) (v 1) (v 0)

include Z in
theorem eff_bad_core_read {w H F N L T c Kp:M.Domain}(ρ:Env M 8)
    (eq:ρ.bound=fun i=>[Kp,c,T,L,N,F,H,w].get i):
    Formula.satisfies ρ effBadCore↔EffBadSpec w H F N L T c Kp:=by
  rw [effBadCore,rt_bexists_sat_l]
  change (∃v:Fin 9→M.Domain,(∀i,M.mem (v i) ((Term.bound (0:Fin 8)).eval ρ))∧_)↔_
  have kp:(Term.bound (0:Fin 8)).eval ρ=Kp:=congrFun eq 0
  rw [kp]
  refine exists_congr fun v=>and_congr_right fun _=>?_
  let η:=rt_push_d ρ 9 v
  have new (i:Fin 9):(Term.bound (Fin.castAdd 8 i)).eval η=v i:=rt_push_new_l ρ v i
  have old (i:Fin 8):(Term.bound (⟨9+i.val,by omega⟩:Fin 17)).eval η=[Kp,c,T,L,N,F,H,w].get i:=
    (rt_push_old_l ρ v i).trans (congrFun eq i)
  rw [effBadInside,Formula.satisfies_conj_iff,effBadFields_sat_l Z,rc_cert_sat_l Z.1]
  change (EffBadFields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∧ _)↔_
  rw [show (Term.bound (16:Fin 17)).eval η=w from old 7,
    show (Term.bound (15:Fin 17)).eval η=H from old 6,
    show (Term.bound (14:Fin 17)).eval η=F from old 5,
    show (Term.bound (13:Fin 17)).eval η=N from old 4,
    show (Term.bound (12:Fin 17)).eval η=L from old 3,
    show (Term.bound (11:Fin 17)).eval η=T from old 2,
    show (Term.bound (10:Fin 17)).eval η=c from old 1,
    show (Term.bound (8:Fin 17)).eval η=v 8 from new 8,
    show (Term.bound (7:Fin 17)).eval η=v 7 from new 7,
    show (Term.bound (6:Fin 17)).eval η=v 6 from new 6,
    show (Term.bound (5:Fin 17)).eval η=v 5 from new 5,
    show (Term.bound (4:Fin 17)).eval η=v 4 from new 4,
    show (Term.bound (3:Fin 17)).eval η=v 3 from new 3,
    show (Term.bound (2:Fin 17)).eval η=v 2 from new 2,
    show (Term.bound (1:Fin 17)).eval η=v 1 from new 1]
  -- The recursion certificate ignores the free variable.
  rw [show (Term.newest:Term 17).eval η=v 0 from new 0]
  apply and_congr Iff.rfl
  have trans {ρ₀ ρ₁:Env M 1}(h:ρ₀.bound=ρ₁.bound)
      (c:Rc_cert_d rd_iter_op_s ρ₀ (v 2) (v 1) (v 0)):
      Rc_cert_d rd_iter_op_s ρ₁ (v 2) (v 1) (v 0):=by
    refine ⟨c.trans,c.domain,c.graph,c.hereditary,c.function,?_⟩
    intro a aa
    obtain ⟨R,rt,cut,law⟩:=c.step a aa
    refine ⟨R,rt,cut,?_⟩
    intro y yt ay
    obtain ⟨u,ut,hu⟩:=law y yt ay
    refine ⟨u,ut,?_⟩
    change Formula.satisfies (((ρ₁.push R).push y).push u) rd_iter_op_s.matrix_binary.toBinarySchema.code.erase
    change Formula.satisfies (((ρ₀.push R).push y).push u) rd_iter_op_s.matrix_binary.toBinarySchema.code.erase at hu
    exact (Formula.closed_env_l rd_iter_op_s.matrix_binary.toBinarySchema.code.erase
      rd_iter_op_s.matrix_binary.toBinarySchema.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>congrFun h i)))))).mp hu
  exact ⟨trans rfl,trans rfl⟩
  all_goals exact Z

include Z in
theorem eff_bad_spec_sound {w H F N L T c Kp:M.Domain}
    (prod:M.IsCartesianProduct J L w w)(np:Npair_d J w N)
    (bad:EffBadSpec w H F N L T c Kp):
    ∃y x t,Fn0_d w w y∧Fn0_d w w x∧Fn0_d w w t∧Rp_d J N y x t∧Branch_d F T t∧¬VpRudLe w H c y:=by
  obtain ⟨v,_,fields,cert⟩:=bad
  obtain ⟨pair,branch,seed,wa,wc,no⟩:=fields
  obtain ⟨yf,xf,tf,rp⟩:=(kq_pair_word_iff_l Z prod np).mp pair
  have sd:=eff_seed_exact_sound seed
  have lev:Rd_iter_d (v 5) w (v 3):=⟨v 0,v 2,v 1,cert,wa,wc⟩
  refine ⟨v 8,v 7,v 6,yf,xf,tf,rp,branch,?_⟩
  rintro ⟨S,C,sd',lev',cy⟩
  obtain rfl:=sd.unique Z sd'
  exact no (rd_iter_unique_l (ZF.models_kpi_l Z) lev' lev ▸ cy)

#print axioms eff_bad_core_read
#print axioms eff_bad_spec_sound
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
