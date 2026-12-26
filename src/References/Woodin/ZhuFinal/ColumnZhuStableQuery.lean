import ColumnZhuStableMinTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
variable {M:Structure.{0}} (Z:M.Models ZF)
set_option maxHeartbeats 4000000

def stableQueryArgs:Fin 12→Term 13:=fun i=>
  ([.bound 2,.bound 3,.bound 4,.bound 5,.bound 6,.bound 7,.bound 8,.bound 9,
    .bound 10,.bound 11,.bound 1,.newest]:List (Term 13)).get i
theorem stableQueryArgs_closed:∀i,(stableQueryArgs i).freeSupport=[]:=by decide

def stableQueryBody (ψ:Formula 1 12):Formula 1 11:=
  .existsE (.existsE (.conj (ψ.bind stableQueryArgs) (.mem (.bound 12) .newest)))

theorem stableQueryBody_closed (ψ:Formula 1 12)(cl:ψ.FreeClosed):
    (stableQueryBody ψ).FreeClosed:=
  ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ stableQueryArgs_closed _).mpr cl,⟨rfl,rfl⟩⟩

noncomputable def zhuStableQueryFormula (φ:Formula 1 4):Formula 1 11:=
  stableQueryBody (zhuStableLeastFormula φ)
theorem zhuStableQueryFormula_closed (φ:Formula 1 4)(cl:φ.FreeClosed):
    (zhuStableQueryFormula φ).FreeClosed:=
  stableQueryBody_closed _ (zhuStableLeastFormula_closed φ cl)

def stableQueryEnv (ρ:Env M 11) (β E:M.Domain):Env M 12:=
  ⟨fun i=>[ρ.bound 0,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,ρ.bound 5,
    ρ.bound 6,ρ.bound 7,ρ.bound 8,ρ.bound 9,β,E].get i,ρ.free⟩

theorem stableQueryBody_read (ψ:Formula 1 12)(ρ:Env M 11):
    Formula.satisfies ρ (stableQueryBody ψ)↔
    ∃β E,Formula.satisfies (stableQueryEnv ρ β E) ψ∧M.mem (ρ.bound 10) E:=by
  simp only [stableQueryBody,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_bind,Formula.satisfies_mem_iff]
  apply exists_congr;intro β;apply exists_congr;intro E
  have eq:Definitional.Env.substitute ((ρ.push β).push E) stableQueryArgs=stableQueryEnv ρ β E:=by
    apply congrArg (fun h=>(⟨h,ρ.free⟩:Env M 12))
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i=>i.elim0)))))))))))) i
  rw [eq]
  rfl

def ZhuDeckBit (φ:Formula 1 4)(d:ZhuStableDeck M)(r:M.Domain):Prop:=
  ∃β E,ZhuDeckLeast φ d β E∧M.mem r E

def zhuDeckQueryEnv (d:ZhuStableDeck M)(r:M.Domain):Env M 11:=
  ⟨fun i=>[d.P,d.L,d.b,d.p,d.τ,d.a,d.R,d.x,d.f,d.g,r].get i,fun _=>d.P⟩

include Z in
theorem zhuStableQueryFormula_read (φ:Formula 1 4)(cl:φ.FreeClosed)
    (d:ZhuStableDeck M)(r:M.Domain):
    Formula.satisfies (zhuDeckQueryEnv d r) (zhuStableQueryFormula φ)↔ZhuDeckBit φ d r:=by
  simp only [zhuStableQueryFormula,stableQueryBody_read,zhuStableLeastFormula_read Z φ cl,
    ZhuDeckBit,ZhuDeckLeast]
  rfl

include Z in
/-- The actual least query reads a fixed literal stable trace. Uniqueness
is obtained from one genuine generic where the certificate-rank
trace formula is functional, not an arbitrary choice of witnesses. -/
theorem zhu_stable_bit_exact (φ:Formula 1 4)(cl:φ.FreeClosed)
    (d:ZhuStableDeck M){β E:M.Domain}(least:ZhuDeckLeast φ d β E)
    {G:M.Domain→Prop}(gen:Generic_d M d.P d.L d.P G)(bg:G d.b)(pg:G d.p)
    (e:FullMap M (extension_l M Z d.P d.L d.P G))
    (ground:∀c,Gval_d M d.P d.L d.P G c (e.map c))
    {u:(extension_l M Z d.P d.L d.P G).Domain}(uv:Qval_d M d.P d.L d.P G d.τ u)
    (functional:∀X Y:(extension_l M Z d.P d.L d.P G).Domain,
      Formula.satisfies (⟨fun i=>[e.map β,X,e.map d.a,u].get i,fun _=>e.map d.P⟩:
        Env (extension_l M Z d.P d.L d.P G) 4) φ→
      Formula.satisfies (⟨fun i=>[e.map β,Y,e.map d.a,u].get i,fun _=>e.map d.P⟩:
        Env (extension_l M Z d.P d.L d.P G) 4) φ→X=Y):
    ∀r,ZhuDeckBit φ d r↔M.mem r E:=by
  intro r
  constructor
  · rintro ⟨γ,B,other,rb⟩
    have eq:=zhu_stable_min_rank_unique Z φ least other
    subst γ
    have be:=zhu_stable_force_unique Z φ cl d.order gen bg pg e ground uv functional other.1.2.2 least.1.2.2
    exact be▸rb
  · intro re
    exact ⟨β,E,least,re⟩

#print axioms zhuStableQueryFormula_read
#print axioms zhu_stable_bit_exact
end UltimateL.RouteCol
