import ColumnZhuClassSystem
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_system_extend {e:FullMap M E} {w R S D b C μ P L o V F X C₀ V' F' X' C₁:M.Domain}{H Q h B Q' h' B':E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (one:ZhuSystem Z e R S o V F X C₀ H Q h B)
    (two:ZhuSystem Z e R S o V' F' X' C₁ H Q' h' B')
    (sub:M.MemberSubset V V'):
    ∀f a,FactorValue e Q h f a→FactorValue e Q' h' f a:=by
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  obtain ⟨xs,down⟩:=zhu_nested_sections Z body (fun p pg=>(base.gen.proper p pg).1) one.ff one.secs two.secs one.car two.car one.trans one.zero sub
  have same:=(zhu_nested_collapse ZE e one.read two.read xs down).2
  intro f a fa
  obtain ⟨b,bB,fb⟩:=two.read.total f (xs f (one.read.bounds f a fa).1)
  exact (same f a b fa fb).symm ▸ fb

include Z ZE in
theorem zhu_class_common {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    {n:Nat} (fs:Fin n→M.Domain) (as':Fin n→E.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (as' i)):
    ∃V F X C Q h B,ZhuSystem Z e R S o V F X C H Q h B∧∀i,FactorValue e Q h (fs i) (as' i):=by
  induction n with
  | zero =>
    obtain ⟨η,V,lev,ov⟩:=ZF.v_cover_l J Z o
    obtain ⟨F,X,C,Q,h,B,sys⟩:=zhu_system_exists Z ZE base lev ov
    exact ⟨V,F,X,C,Q,h,B,sys,fun i=>i.elim0⟩
  | succ n ih =>
    obtain ⟨V,F,X,C₀,Q,h,B,one,tail⟩:=ih (fun i=>fs i.succ) (fun i=>as' i.succ) (fun i=>vals i.succ)
    obtain ⟨U,G,Y,C₁,Q₁,h₁,B₁,two,head⟩:=vals 0
    obtain ⟨V₁,pr⟩:=KP.exists_pair K V U
    obtain ⟨η,W,lev,vr⟩:=ZF.v_cover_l J Z V₁
    have wt:=v_transitive_l J lev
    have vw:=wt V₁ vr V ((pr V).mpr (.inl rfl))
    have uw:=wt V₁ vr U ((pr U).mpr (.inr rfl))
    obtain ⟨F',X',C₂,Q₂,h₂,B₂,sys⟩:=zhu_system_exists Z ZE base lev (wt V vw o one.ov)
    have t i:=zhu_system_extend Z ZE base one sys (wt V vw) _ _ (tail i)
    have hd:=zhu_system_extend Z ZE base two sys (wt U uw) _ _ head
    exact ⟨W,F',X',C₂,Q₂,h₂,B₂,sys,Fin.cases hd t⟩

include Z ZE in
theorem zhu_class_compare {e:FullMap M E} {w R S D b C μ P L o f g:M.Domain}{H a c:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (fa:ZhuClassValue Z e R S o H f a) (gc:ZhuClassValue Z e R S o H g c):
    (a=c↔ZhuGenericEq e H f g)∧(E.mem a c↔ZhuGenericLt e H f g):=by
  obtain ⟨V,F,X,C,Q,h,B,sys,vals⟩:=zhu_class_common Z ZE base (fun i:Fin 2=>[f,g].get i) (fun i:Fin 2=>[a,c].get i)
    (Fin.cases fa (Fin.cases gc (fun i=>i.elim0)))
  exact ⟨sys.read.eq_read f g a c (vals 0) (vals 1),sys.read.mem_read f g a c (vals 0) (vals 1)⟩

include Z ZE in
theorem zhu_class_delta {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    {n:Nat} {φ:Formula 1 n} (dp:φ.IsDelta0) (cl:φ.FreeClosed)
    (fs:Fin n→M.Domain) (as':Fin n→E.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (as' i)) (free:FreeVarId→E.Domain):
    GroundLarge (fun p=>E.mem (e.map p) H) (GroundTruthAt φ fs)↔Formula.satisfies (⟨as',free⟩:Env E n) φ:=by
  obtain ⟨V,F,X,C,Q,h,B,sys,val⟩:=zhu_class_common Z ZE base fs as' vals
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  exact zhu_factor_los_delta Z ZE e base.real base.ord body base.order base.gen sys.secs sys.car sys.trans
    (fun x xr=>by obtain ⟨Y,_,xY⟩:=sys.ff.2.2 x xr; exact ⟨Y,xY,sys.zero x Y xY⟩) sys.read dp cl fs as' val free

include Z in
theorem zhu_class_transitive {e:FullMap M E} {R S o:M.Domain}{H a c:E.Domain}{f:M.Domain}
    (fa:ZhuClassValue Z e R S o H f a) (ca:E.mem c a):
    ∃g,ZhuClassValue Z e R S o H g c:=by
  obtain ⟨V,F,X,C,Q,h,B,sys,val⟩:=fa
  obtain ⟨g,gx,gc⟩:=sys.read.onto c (sys.read.trans a (sys.read.bounds f a val).2 c ca)
  exact ⟨g,V,F,X,C,Q,h,B,sys,gc⟩

#print axioms zhu_system_extend
#print axioms zhu_class_common
#print axioms zhu_class_compare
#print axioms zhu_class_delta
#print axioms zhu_class_transitive
end UltimateL.RouteCol
