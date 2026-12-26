import UBVopenkaCodeFromPayoff
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- Pull the literal original payoff through a full, same-ordinal map;
the real space of the smaller model need not be the ambient one. -/
theorem vp_local_payoff_generic {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (allOrd : ∀ α,M.IsOrdinal α → ∃ b,N.IsOrdinal b ∧ e.map b=α)
    {s v r : N.Domain} {w R A : M.Domain}
    (real : Baire_d J w R) (localReal : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (ev : e.map v=w)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[e.map s,y].get i,fun _=>e.map s⟩ : Env M 2) (vpPay_m φ))) :
    ∃ a : N.Domain,N.MemberSubset a r ∧
      (∀ y,M.mem y (e.map a) ↔ M.mem y A ∧ M.mem y (e.map r)) ∧
      (∀ y,N.mem y r → (N.mem y a ↔ Formula.satisfies
        (⟨fun i=>[s,y].get i,fun _=>s⟩ : Env N 2) (vpPay_m φ))) := by
  let η : Env N 1 := ⟨fun _=>s,fun _=>s⟩
  let ix : Fin 2 → Fin 2 := Fin.cases 1 (fun _=>0)
  let ψ : UnarySchema 1 := ⟨Definitional.ClosedFormula.of_open ((vpPay_m φ).rename ix)
    ((Definitional.Formula.freeClosed_rename ix (vpPay_m φ)).mpr (vpPay_closed φ closed))⟩
  have read y : ψ.denote η y ↔ Formula.satisfies
      (⟨fun i=>[s,y].get i,fun _=>s⟩ : Env N 2) (vpPay_m φ) := by
    simp only [ψ,schema_eval,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_rename]
    exact Formula.closed_env_l _ (vpPay_closed φ closed)
      (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  obtain ⟨a,aa⟩ := ZF.separation_exists_d W ψ η r
  have native y : N.mem y a ↔ N.mem y r ∧ Formula.satisfies
      (⟨fun i=>[s,y].get i,fun _=>s⟩ : Env N 2) (vpPay_m φ) :=
    (aa y).trans (and_congr Iff.rfl (read y))
  have transfer (b : N.Domain) :
      Formula.satisfies (⟨fun i=>[s,b].get i,fun _=>s⟩ : Env N 2) (vpPay_m φ) ↔
      Formula.satisfies (⟨fun i=>[e.map s,e.map b].get i,fun _=>e.map s⟩ : Env M 2) (vpPay_m φ) := (vpPay_image Z W e allOrd φ closed
      (⟨fun i=>[s,b].get i,fun _=>s⟩ : Env N 2)).trans
      (Formula.closed_env_l _ (vpPay_closed φ closed)
        (η := (⟨fun i=>[e.map s,e.map b].get i,fun _=>e.map s⟩ : Env M 2))
        (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  refine ⟨a,fun y ya => ((native y).mp ya).1,?_ ,?_⟩
  · intro y
    constructor
    · intro ya
      obtain ⟨b,ba,rfl⟩ := (e.full a y).mp ya
      have br := (native b).mp ba
      have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((localReal.2 b).mp br.1)
      have yr : M.mem (e.map b) R := (real.2 _).mpr (ev ▸ fn)
      exact ⟨(pay _ yr).mpr ((transfer b).mp br.2),e.mem.mpr br.1⟩
    · rintro ⟨ya,yr⟩
      obtain ⟨b,br,rfl⟩ := (e.full r y).mp yr
      exact e.mem.mpr ((native b).mpr ⟨br,(transfer b).mpr ((pay _ (sub _ ya)).mp ya)⟩)
  · intro y yr
    exact (native y).trans (and_iff_right yr)

#print axioms vp_local_payoff_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka
