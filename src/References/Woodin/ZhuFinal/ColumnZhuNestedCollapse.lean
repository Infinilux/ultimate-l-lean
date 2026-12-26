import ColumnZhuNestedSections
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E:Structure.{0}} (ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

set_predicate ZhuValue / zhuValue_m (Q h f a) in M :=
  ⟪∃ q,rd_entry0_sat_l(f,q,Q)∧rd_entry0_sat_l(q,a,h)⟫

include ZE in
/-- All comparisons are read in the same genuine generic filter. The
bad set is an actual set in E, so Foundation is internal and no
external well-foundedness of generic quotients is used. -/
theorem zhu_nested_collapse (e:FullMap M E) {X X':M.Domain} {H Q h B Q' h' B':E.Domain}
    (r:FactorCollapseRead e X H Q h B) (s:FactorCollapseRead e X' H Q' h' B')
    (sub:M.MemberSubset X X')
    (down:∀f g,M.mem f X'→M.mem g X→
      GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃u v,Rd_entry_d x u f∧Rd_entry_d x v g∧M.mem u v)→
      ∃t,M.mem t X∧GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃v,Rd_entry_d x v f∧Rd_entry_d x v t)):
    E.MemberSubset B B'∧∀f a b,FactorValue e Q h f a→FactorValue e Q' h' f b→a=b:=by
  let X0:=e.map X
  obtainₛ Bad,br := ⟪a∈B | ∃ f∈X0,∃ b∈B',ZhuValue(Q,h,f,a)∧ZhuValue(Q',h',f,b)∧a≠b⟫
  have bad a:E.mem a Bad↔E.mem a B∧∃ f,M.mem f X∧∃b,E.mem b B'∧
      FactorValue e Q h f a∧FactorValue e Q' h' f b∧a≠b:=by
    refine (br a).trans (and_congr_right fun _=>?_ )
    constructor
    · rintro ⟨u,uu,b,bb,ua,ub,ne⟩
      obtain ⟨f,fx,rfl⟩:=(e.full X u).mp uu
      exact ⟨f,fx,b,bb,ua,ub,ne⟩
    · rintro ⟨f,fx,b,bb,fa,fb,ne⟩
      exact ⟨e.map f,e.mem.mpr fx,b,bb,fa,fb,ne⟩
  have no:∀a,¬E.mem a Bad:=by
    intro a ab
    obtain ⟨v,vb,min⟩:=KP.mem_minimal_exists_d KE ⟨a,ab⟩
    obtain ⟨vB,g,gx,w,wB,gv,gw,ne⟩:=(bad v).mp vb
    have eq:=ZE.1.eq_of_same_members v w (fun t=>⟨?_,?_⟩)
    · exact ne eq
    · intro tv
      obtain ⟨f,fx,ft⟩:=r.onto t (r.trans v vB t tv)
      obtain ⟨t',t'B,ft'⟩:=s.total f (sub f fx)
      have t'w: E.mem t' w:=(s.mem_read f g t' w ft' gw).mpr ((r.mem_read f g t v ft gv).mp tv)
      have teq:t=t':=Classical.byContradiction fun neq=>min t ((bad t).mpr
        ⟨r.trans v vB t tv,f,fx,t',t'B,ft,ft',neq⟩) tv
      exact teq.symm ▸ t'w
    · intro tw
      obtain ⟨f,fx,ft⟩:=s.onto t (s.trans w wB t tw)
      obtain ⟨u,ux,fu⟩:=down f g fx gx ((s.mem_read f g t w ft gw).mp tw)
      obtain ⟨b,bB,ub⟩:=r.total u ux
      obtain ⟨b',b'B,ub'⟩:=s.total u (sub u ux)
      have tb':t=b':=(s.eq_read f u t b' ft ub').mpr fu
      have bv:E.mem b v:=(r.mem_read u g b v ub gv).mpr ((s.mem_read u g b' w ub' gw).mp (tb' ▸ tw))
      have eq:b=b':=Classical.byContradiction fun neq=>min b ((bad b).mpr ⟨bB,u,ux,b',b'B,ub,ub',neq⟩) bv
      exact tb'.trans eq.symm ▸ bv
  have same f a b (fa:FactorValue e Q h f a) (fb:FactorValue e Q' h' f b):a=b:=by
    apply Classical.byContradiction
    intro neq
    have fx:=(r.bounds f a fa).1
    exact no a ((bad a).mpr ⟨(r.bounds f a fa).2,f,fx,b,(s.bounds f b fb).2,fa,fb,neq⟩)
  refine ⟨?_,same⟩
  intro a aB
  obtain ⟨f,fx,fa⟩:=r.onto a aB
  obtain ⟨b,bB,fb⟩:=s.total f (sub f fx)
  exact (same f a b fa fb).symm ▸ bB

#print axioms zhu_nested_collapse
end UltimateL.RouteCol
