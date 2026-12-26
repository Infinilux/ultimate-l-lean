import ColumnLCFDInstructionCode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem mixed_frame_normal {w R Hist θ D P y:M.Domain}
    (f:AtomFrame Z w R Hist θ D)
    (pack:LCAtomPacket (M:=M) P w R f.Y f.model f.C f.N f.z f.o f.t f.u D)
    (yr:M.mem y R) (φ:Formula 1 4) (cl:φ.FreeClosed) (ref:Lr_reflect_d (M:=M) φ f.Y):
    ∃r,M.mem r R∧∀H c,M.mem H Hist→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
        Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) φ):=by
  obtain ⟨a,ar,read⟩:=atom_frame_fixed_query Z f yr φ cl ref
  have zw:=num_mem_l Z.1 f.real.1 f.nz
  have ne:f.z≠f.o:=by
    intro e
    exact (show (0:Nat)≠1 by decide) (num_injective_l K f.nz (e.symm ▸ f.no))
  obtain ⟨t,tf,tr⟩:=ZF.exists_constantFunction Z I (source:=w) zw
  have tt:M.mem t R:=(f.real.2 t).mpr tf
  obtain ⟨r,rr,split⟩:=gh_split_pair Z f.real tt ar
  refine ⟨r,rr,fun H c hh ct=>?_⟩
  have sat:LCPackedAtom Z P H c a↔LCFormulaAtom Z w R f.Y f.model f.C f.N f.z f.o f.t f.u D H c a:=by
    constructor
    · rintro ⟨w',R',X',model',C',N',z',o',t',u',D',p',truth⟩
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=atom_packet_unique Z pack p'
      exact truth
    · exact fun h=>⟨w,R,f.Y,f.model,f.C,f.N,f.z,f.o,f.t,f.u,D,pack,h⟩
  exact (mixed_schema_read Z pack).trans ((mixed_atom_normal Z f.real rr tt ar split
    ((tr f.z f.z).mpr ⟨zw,rfl⟩) ne).trans (sat.trans (read H c hh ct)))

theorem mixed_frame_instruction {w R Hist θ D P y:M.Domain}
    (f:AtomFrame Z w R Hist θ D)
    (pack:LCAtomPacket (M:=M) P w R f.Y f.model f.C f.N f.z f.o f.t f.u D)
    (yr:M.mem y R) (φ:Formula 1 4) (cl:φ.FreeClosed) (ref:Lr_reflect_d (M:=M) φ f.Y):
    ∃r,M.mem r R∧∀H c,M.mem H Hist→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
        ∀s,M.mem s R→∀u,M.mem u R→GhSplit Z w u y s→
          Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env M 4) φ→
          mixed_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) s):=by
  obtain ⟨n,nr,code⟩:=universal_instruction_code Z f.real f.src f.codes f.number f.nz f.no f.nt f.nu f.DY φ cl
  have zw:=num_mem_l Z.1 f.real.1 f.nz
  have ow:=num_mem_l Z.1 f.real.1 f.no
  obtain ⟨tag,tf,tr⟩:=ZF.exists_constantFunction Z I (source:=w) ow
  have tagr:M.mem tag R:=(f.real.2 tag).mpr tf
  have mark:Rd_entry_d f.z f.o tag:=(tr f.z f.o).mpr ⟨zw,rfl⟩
  obtain ⟨v,vr,nysplit⟩:=gh_split_pair Z f.real nr yr
  obtain ⟨r,rr,tsplit⟩:=gh_split_pair Z f.real tagr vr
  refine ⟨r,rr,fun H c hh ct=>?_⟩
  have hx:=f.trans Hist f.hY H hh
  have cx:=f.trans θ f.θY c ct
  have instr {u a:M.Domain} (ur:M.mem u R) (split:GhSplit Z w a n u):
      LCPackedAtom Z P H c a↔Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env M 4) φ:=by
    have uy:=f.trans R f.rY u ur
    let ρ:Env M 4:=⟨fun i=>[u,H,c,D].get i,fun _=>D⟩
    let η:Env (smdl_structure_l I (R:=f.rel) f.src.2.1) 4:=
      ⟨fun i=>[⟨u,uy⟩,⟨H,hx⟩,⟨c,cx⟩,⟨D,f.DY⟩].get i,fun _=>⟨D,f.DY⟩⟩
    have sat:LCPackedAtom Z P H c a↔LCFormulaAtom Z w R f.Y f.model f.C f.N f.z f.o f.t f.u D H c a:=by
      constructor
      · rintro ⟨w',R',X',model',C',N',z',o',t',u',D',p',truth⟩
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=atom_packet_unique Z pack p'
        exact truth
      · exact fun h=>⟨w,R,f.Y,f.model,f.C,f.N,f.z,f.o,f.t,f.u,D,pack,h⟩
    exact sat.trans ((code u ur uy a split H c hx cx).trans
      ((lr_model_l I f.src f.membership f.trans φ cl ref ρ η
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))).symm))
  refine (mixed_schema_read Z pack).trans ((mixed_atom_instruction Z rr tagr vr tsplit mark).trans ⟨?_,?_⟩)
  · intro all s sr u ur ys truth
    obtain ⟨a,ar,nu⟩:=gh_split_pair Z f.real nr ur
    exact (mixed_schema_read Z pack).mpr (all s sr
      ⟨tag,tagr,v,vr,tsplit,mark,n,nr,y,yr,nysplit,u,ur,a,ar,ys,nu,(instr ur nu).mpr truth⟩)
  · intro all s sr edge
    obtain ⟨t',_,v',_,sp,_,n',_,y',_,ny',u,ur,a,_,ys,nu,truth⟩:=edge
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z f.real.1 tsplit sp
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z f.real.1 nysplit ny'
    exact (mixed_schema_read Z pack).mp (all s sr u ur ys ((instr ur nu).mp truth))

#print axioms mixed_frame_normal
#print axioms mixed_frame_instruction
end UltimateL.RouteCol.LCFD
