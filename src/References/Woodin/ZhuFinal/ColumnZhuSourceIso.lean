import ColumnZhuBornCheckedAgreement
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {S Y:Structure.{0}}
set_option maxHeartbeats 2200000

/-- Once the literal fixed source packet and symmetric reals are
identified by the genuine tail-extension isomorphism, exactly that
native finite source sentence is preserved. -/
theorem zhu_gtg_source_inner_iso (e:FullMap S Y)(onto:Function.Surjective e.map)
    {R p:S.Domain}{R' p':Y.Domain}(re:e.map R=R')(pe:e.map p=p'):
    Formula.satisfies (⟨fun i=>[R,p].get i,fun _=>R⟩:Env S 2) zhuGTGSourceInner↔
      Formula.satisfies (⟨fun i=>[R',p'].get i,fun _=>R'⟩:Env Y 2) zhuGTGSourceInner:=by
  subst R' p'
  let ρ:Env S 2:=⟨fun i=>[R,p].get i,fun _=>R⟩
  let σ:Env Y 2:=⟨fun i=>[e.map R,e.map p].get i,fun _=>e.map R⟩
  have rows:(image_env_l e.map ρ).bound=σ.bound:=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  exact (formula_image_l e.map onto (fun _ _=>e.mem.symm) zhuGTGSourceInner ρ).trans
    (Formula.closed_env_l _ zhuGTGSourceInner_closed rows)

/-- The same genuine isomorphism transports the fixed membership bit
at a literal old-real value. This is not arbitrary elementarity of
the inclusion into a bigger forcing extension. -/
theorem zhu_gtg_inner_bit_iso (e:FullMap S Y)(onto:Function.Surjective e.map)
    {R p x:S.Domain}{R' p' x':Y.Domain}(re:e.map R=R')(pe:e.map p=p')(xe:e.map x=x'):
    Formula.satisfies (⟨fun i=>[R,p,x].get i,fun _=>R⟩:Env S 3) zhuStableInnerFormula↔
      Formula.satisfies (⟨fun i=>[R',p',x'].get i,fun _=>R'⟩:Env Y 3) zhuStableInnerFormula:=by
  subst R' p' x'
  let ρ:Env S 3:=⟨fun i=>[R,p,x].get i,fun _=>R⟩
  let σ:Env Y 3:=⟨fun i=>[e.map R,e.map p,e.map x].get i,fun _=>e.map R⟩
  have rows:(image_env_l e.map ρ).bound=σ.bound:=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact (formula_image_l e.map onto (fun _ _=>e.mem.symm) zhuStableInnerFormula ρ).trans
    (Formula.closed_env_l _ zhuStableInnerFormula_closed rows)

#print axioms zhu_gtg_source_inner_iso
#print axioms zhu_gtg_inner_bit_iso
end UltimateL.RouteCol
