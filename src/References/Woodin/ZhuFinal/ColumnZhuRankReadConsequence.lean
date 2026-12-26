import ColumnZhuPrefixRankQuery
import ColumnZhuRankQueryTransport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {E:Structure.{0}} (EZ:E.Models ZF)
set_option maxHeartbeats 2200000

/-- Consequence of an actual signed rank query once a fixed native
rank interpretation is known. This small lemma isolates the exact
subtype equalities from the larger forcing construction. -/
theorem zhu_rank_read_consequence
    {m w a x:E.Domain} {sign:Bool} (r:ZhuRankQueryRead EZ m w a x sign)
    (dn:Nonempty {x // E.mem x r.V})(DZ:(rt_model_l r.V dn).Models ZF)
    (w0 a0:(rt_model_l r.V dn).Domain)(we:w0.val=w)(ae:a0.val=a)
    (P:E.Domain→Prop)
    (signs:∀u:(rt_model_l r.V dn).Domain,ZhuStableContinuationQuery DZ w0 a0 u↔P u.val):
    if sign then P x else ¬P x:=by
  let v:(rt_model_l r.V dn).Domain:=⟨x,(r.range x).mpr ⟨r.xL,r.xEq⟩⟩
  let q:(rt_model_l r.V dn).Domain:=⟨r.e.map r.wL,(r.range _).mpr ⟨r.wL,rfl⟩⟩
  let b:(rt_model_l r.V dn).Domain:=⟨r.e.map r.aL,(r.range _).mpr ⟨r.aL,rfl⟩⟩
  let u:(rt_model_l r.V dn).Domain:=⟨r.e.map r.xL,(r.range _).mpr ⟨r.xL,rfl⟩⟩
  have eqw:q=w0:=Subtype.ext (r.wEq.trans we.symm)
  have eqa:b=a0:=Subtype.ext (r.aEq.trans ae.symm)
  have equ:u=v:=Subtype.ext r.xEq
  have qry:ZhuStableContinuationQuery r.ZL r.wL r.aL r.xL↔ZhuStableContinuationQuery DZ q b u:=
    zhu_rank_query_transport r.ZL r.e r.range dn DZ r.wL r.aL r.xL
  have qry':ZhuStableContinuationQuery r.ZL r.wL r.aL r.xL↔ZhuStableContinuationQuery DZ w0 a0 v:=by
    simpa only [eqw,eqa,equ] using qry
  have same:=qry'.trans (signs v)
  cases sign
  · exact fun hx=>r.truth (same.mpr hx)
  · exact same.mp r.truth

#print axioms zhu_rank_read_consequence
end UltimateL.RouteCol
