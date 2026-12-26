import ColumnLCFDUniversalAtom
import YesMetaZFC.Model.SetTheory.LevyReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure AtomFrame (w R Hist θ D:M.Domain) where
  Y : M.Domain
  α : M.Domain
  model : M.Domain
  rel : M.Domain
  C : M.Domain
  N : M.Domain
  z : M.Domain
  o : M.Domain
  t : M.Domain
  u : M.Domain
  real : Baire_d I w R
  trans : M.TransitiveSet Y
  rY : M.mem R Y
  hY : M.mem Hist Y
  θY : M.mem θ Y
  DY : M.mem D Y
  src : Smdl_d I model Y rel
  membership : ∀x y,M.PairMember I x y rel↔M.mem x Y∧M.mem y Y∧M.mem x y
  codes : Scode_d I w C
  number : M.IsSetInjectionFromTo I N C w
  nz : Num_d 0 z
  no : Num_d 1 o
  nt : Num_d 2 t
  nu : Num_d 3 u

theorem atom_frame_exists (tests:List Lr_formula)
    {w R Hist θ D L:M.Domain} (real:Baire_d I w R)
    (rL:M.mem R L) (hL:M.mem Hist L) (θL:M.mem θ L) (dL:M.mem D L):
    ∃f:AtomFrame Z w R Hist θ D,∀φ,φ∈tests→Lr_reflect_d (M:=M) φ.2.1 f.Y:=by
  obtain ⟨α,Y,vr,_,ly,ref⟩:=ZF.lr_finite_l I Z tests L
  have tr:=v_transitive_l I vr
  have sub:=tr L ly
  obtain ⟨model,rel,sm,read⟩:=smdl_membership_l I Z (show ∃x,M.mem x Y from ⟨L,ly⟩)
  obtain ⟨C,N,codes,num⟩:=scode_numbering_l I Z real.1
  obtain ⟨z,nz⟩:=num_exists_l K 0
  obtain ⟨o,no⟩:=num_exists_l K 1
  obtain ⟨t,nt⟩:=num_exists_l K 2
  obtain ⟨u,nu⟩:=num_exists_l K 3
  exact ⟨⟨Y,α,model,rel,C,N,z,o,t,u,real,tr,sub R rL,sub Hist hL,sub θ θL,sub D dL,sm,read,codes,num,nz,no,nt,nu⟩,ref⟩

/-- Each fixed formula from the finite adequacy list has one literal
real code, working simultaneously for every actual history and every
actual ordinal candidate. -/
theorem atom_frame_fixed_query {w R Hist θ D y:M.Domain}
    (f:AtomFrame Z w R Hist θ D) (yr:M.mem y R)
    (φ:Formula 1 4) (cl:φ.FreeClosed) (ref:Lr_reflect_d (M:=M) φ f.Y):
    ∃r,M.mem r R∧∀H c,M.mem H Hist→M.mem c θ→
      (LCFormulaAtom Z w R f.Y f.model f.C f.N f.z f.o f.t f.u D H c r↔
        Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) φ):=by
  have yY:=f.trans R f.rY y yr
  obtain ⟨r,rr,read⟩:=universal_atom_code Z f.real f.src f.codes f.number f.nz f.no f.nt f.nu f.DY yr yY φ cl
  refine ⟨r,rr,fun H c hh ct=>?_⟩
  have hY:=f.trans Hist f.hY H hh
  have cY:=f.trans θ f.θY c ct
  let ρ:Env M 4:=⟨fun i=>[y,H,c,D].get i,fun _=>D⟩
  let η:Env (smdl_structure_l I (R:=f.rel) f.src.2.1) 4:=
    ⟨fun i=>[⟨y,yY⟩,⟨H,hY⟩,⟨c,cY⟩,⟨D,f.DY⟩].get i,fun _=>⟨D,f.DY⟩⟩
  exact (read H c hY cY).trans
    ((lr_model_l I f.src f.membership f.trans φ cl ref ρ η
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))).symm)

#print axioms atom_frame_exists
#print axioms atom_frame_fixed_query
end UltimateL.RouteCol.LCFD
