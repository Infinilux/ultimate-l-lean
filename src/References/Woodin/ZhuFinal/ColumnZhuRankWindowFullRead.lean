import ColumnZhuRankWindowActualBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 5000000

/-- A literal full map whose range is exactly the actual rank carrier
gives semantic truth of the relativized formula. No elementarity
of the rank inclusion is used: this is the membership isomorphism
onto the indicated window. -/
theorem zhu_rank_window_full_read (j:FullMap M N){D:N.Domain}
    (tr:N.TransitiveSet D)(range:∀a,N.mem a D↔∃x,j.map x=a)
    {n k:Nat}(φ:Formula 1 n)(closed:φ.FreeClosed)(ρ:Env N k)(p:Term k)(args:Fin n→Term k)
    (dEq:p.eval ρ=D)(η:Env M n)(pins:∀i,(args i).eval ρ=j.map (η.bound i)):
    Formula.satisfies ρ (lr_rel_m φ p args)↔Formula.satisfies η φ:=by
  let hn:Nonempty {a // N.mem a D}:=⟨⟨j.map (Classical.choice M.nonempty),(range _).mpr ⟨_,rfl⟩⟩⟩
  let g:M.Domain→(rt_model_l D hn).Domain:=fun x=>⟨j.map x,(range _).mpr ⟨x,rfl⟩⟩
  have sur:Function.Surjective g:=by
    intro a
    obtain ⟨x,h⟩:=(range a.val).mp a.property
    exact ⟨x,Subtype.ext h⟩
  have mem (a b:M.Domain):M.mem a b↔(rt_model_l D hn).mem (g a) (g b):=j.mem.symm
  exact (sc_relative_sat_l tr hn φ closed (image_env_l g η) ρ p args dEq pins).trans
    (formula_image_l g sur mem φ η).symm

#print axioms zhu_rank_window_full_read
end UltimateL.RouteCol
