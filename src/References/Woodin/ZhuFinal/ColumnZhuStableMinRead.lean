import ColumnZhuStableMinSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

def stableMinReplace (ρ:Env M 12) (q B:M.Domain):Env M 12:=
  ⟨fun i=>([ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,
    ρ.bound 7,ρ.bound 8,ρ.bound 9,q,B]:List M.Domain).get i,ρ.free⟩

theorem stableMinFormula_read (ψ:Formula 1 12) (ρ:Env M 12):
    Formula.satisfies ρ (stableMinFormula ψ)↔Formula.satisfies ρ ψ∧
      ∀γ,M.mem γ (ρ.bound 10)→∀B,¬Formula.satisfies (stableMinReplace ρ γ B) ψ:=by
  simp only [stableMinFormula,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_bind]
  apply and_congr_right;intro _
  apply forall_congr';intro q
  apply imp_congr_right;intro _
  apply forall_congr';intro B
  apply not_congr
  have eq:Definitional.Env.substitute ((ρ.push q).push B) stableMinArgs=stableMinReplace ρ q B:=by
    apply congrArg (fun h=>(⟨h,ρ.free⟩:Env M 12))
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i=>i.elim0)))))))))))) i
  rw [eq]

include Z in
theorem zhuStableLeastFormula_read (φ:Formula 1 4) (hc:φ.FreeClosed) (ρ:Env M 12):
    Formula.satisfies ρ (zhuStableLeastFormula φ)↔
    ZhuStableLeast φ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)
      (ρ.bound 10) (ρ.bound 11):=by
  simp only [zhuStableLeastFormula,stableMinFormula_read,ZhuStableLeast,
    zhuStableCandidateFormula_read Z φ hc]
  rfl

def stableMinWitnessArgs : Fin 12→Term 12 :=fun i=>
    ([.bound 2,.bound 3,.bound 4,.bound 5,.bound 6,.bound 7,.bound 8,
      .bound 9,.bound 10,.bound 11,.bound 1,.newest]:List (Term 12)).get i

theorem stableMinWitnessArgs_closed:∀i,(stableMinWitnessArgs i).freeSupport=[]:=by decide

def stableMinBody (ψ:Formula 1 12):Formula 1 11:=
  .existsE (ψ.bind stableMinWitnessArgs)

theorem stableMinBody_closed (ψ:Formula 1 12) (cl:ψ.FreeClosed):
    (stableMinBody ψ).FreeClosed:=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ stableMinWitnessArgs_closed _).mpr cl

def stableMinAppend (ρ:Env M 10) (q B:M.Domain):Env M 12:=
  ⟨fun i=>([ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,ρ.bound 6,
    ρ.bound 7,ρ.bound 8,ρ.bound 9,q,B]:List M.Domain).get i,ρ.free⟩

theorem stableMinBody_read (ψ:Formula 1 12) (ρ:Env M 10) (q:M.Domain):
    Formula.satisfies (ρ.push q) (stableMinBody ψ)↔
    ∃B,Formula.satisfies (stableMinAppend ρ q B) ψ:=by
  simp only [stableMinBody,Formula.satisfies_exists_iff,Formula.satisfies_bind]
  apply exists_congr;intro B
  have eq:Definitional.Env.substitute ((ρ.push q).push B) stableMinWitnessArgs=stableMinAppend ρ q B:=by
    apply congrArg (fun h=>(⟨h,ρ.free⟩:Env M 12))
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i=>i.elim0)))))))))))) i
  rw [eq]

include Z in
theorem stable_min_exists_generic (ψ:Formula 1 12) (cl:ψ.FreeClosed) (ρ:Env M 10)
    {β E:M.Domain}(ord:M.IsOrdinal β)(hit:Formula.satisfies (stableMinAppend ρ β E) ψ):
    ∃γ B,M.IsOrdinal γ∧Formula.satisfies (stableMinAppend ρ γ B) ψ∧
      ∀q,M.mem q γ→∀D,¬Formula.satisfies (stableMinAppend ρ q D) ψ:=by
  let sch:UnarySchema 10:=⟨Definitional.ClosedFormula.of_open (stableMinBody ψ) (stableMinBody_closed ψ cl)⟩
  have read q:sch.denote ρ q↔∃B,Formula.satisfies (stableMinAppend ρ q B) ψ:=by
    simp only [sch,schema_eval,Definitional.ClosedFormula.erase_of_open]
    exact stableMinBody_read ψ ρ q
  obtain ⟨γ,og,yes,least⟩:=ZF.ordinal_min_l Z sch ρ ord ((read β).mpr ⟨E,hit⟩)
  obtain ⟨B,byes⟩:=(read γ).mp yes
  exact ⟨γ,B,og,byes,fun q qγ D h=>least q qγ ((read q).mpr ⟨D,h⟩)⟩

include Z in
theorem zhu_stable_min_exists (φ:Formula 1 4) (hc:φ.FreeClosed)
    {P L b p τ a R x f g β E:M.Domain}
    (start:ZhuStableCandidate φ P L b p τ a R x f g β E):
    ∃γ B,ZhuStableLeast φ P L b p τ a R x f g γ B:=by
  let ρ:Env M 10:=⟨fun i=>[P,L,b,p,τ,a,R,x,f,g].get i,fun _=>P⟩
  have read q B:Formula.satisfies (stableMinAppend ρ q B) (zhuStableCandidateFormula φ)↔
      ZhuStableCandidate φ P L b p τ a R x f g q B:=zhuStableCandidateFormula_read Z φ hc _
  obtain ⟨γ,B,_,hit,least⟩:=stable_min_exists_generic Z _ (zhuStableCandidateFormula_closed φ hc) ρ
    start.1 ((read β E).mpr start)
  exact ⟨γ,B,(read γ B).mp hit,fun q qγ D hd=>least q qγ D ((read q D).mpr hd)⟩

include Z in
theorem zhu_stable_min_rank_unique (φ:Formula 1 4)
    {P L b p τ a R x f g β E γ B:M.Domain}
    (u:ZhuStableLeast φ P L b p τ a R x f g β E)
    (v:ZhuStableLeast φ P L b p τ a R x f g γ B):β=γ:=by
  rcases KP.ordinal_trichotomy_l K u.1.1 v.1.1 with eq|lt|gt
  · exact eq
  · exact (v.2 β lt E u.1).elim
  · exact (u.2 γ gt B v.1).elim

#print axioms zhuStableLeastFormula_read
#print axioms zhu_stable_min_exists
#print axioms zhu_stable_min_rank_unique
end UltimateL.RouteCol
