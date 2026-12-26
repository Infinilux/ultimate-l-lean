import ColumnZhuOriginalWindowActual
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 3500000

/-- Actual rank RANGE, not arbitrary elementarity, identifies the
fixed outer sign in a native intermediate prefix extension with the
same literal membership-window formula. -/
theorem zhu_rank_query_transport (e:FullMap M N){D:N.Domain}
    (range:∀x,N.mem x D↔∃y,e.map y=x)
    (dn:Nonempty {x // N.mem x D})(DZ:(rt_model_l D dn).Models ZF)
    (w a u:M.Domain):
    ZhuStableContinuationQuery Z w a u↔
      ZhuStableContinuationQuery DZ ⟨e.map w,(range _).mpr ⟨w,rfl⟩⟩
        ⟨e.map a,(range _).mpr ⟨a,rfl⟩⟩ ⟨e.map u,(range _).mpr ⟨u,rfl⟩⟩:=by
  let L:=rt_model_l D dn
  let j:M.Domain→L.Domain:=fun x=>⟨e.map x,(range _).mpr ⟨x,rfl⟩⟩
  have onto:Function.Surjective j:=by
    intro x
    obtain ⟨y,h⟩:=(range x.val).mp x.property
    exact ⟨y,Subtype.ext h⟩
  have mem (x y:M.Domain):M.mem x y↔L.mem (j x) (j y):=e.mem.symm
  let ρ:Env M 4:=⟨fun i=>[w,w,a,u].get i,fun _=>w⟩
  let σ:Env L 4:=⟨fun i=>[j w,j w,j a,j u].get i,fun _=>j w⟩
  have rows:(image_env_l j ρ).bound=σ.bound:=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  exact (zhuStableContinuationFormula_read Z ρ).symm.trans ((formula_image_l j onto mem zhuStableContinuationFormula ρ).trans
    ((Formula.closed_env_l _ zhuStableContinuationFormula_closed rows).trans (zhuStableContinuationFormula_read DZ σ)))

#print axioms zhu_rank_query_transport
end UltimateL.RouteCol
