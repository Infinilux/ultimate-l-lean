import ColumnZhuTraceBitCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 4000000

include Z in
theorem zhu_nested_sections {R S V V' F F' P X X' C o:M.Domain}
    {G:M.Domain→Prop}
    (pc:ZhuBodyLaw R P G) (proper:∀p,G p→M.mem p P)
    (ff:M.IsSetFunctionFromTo J F R C)
    (secs:RelSectionSet R F V X) (secs':RelSectionSet R F' V' X')
    (car:∀x Y,Rd_entry_d x Y F→BoundFactorCarrier (M:=M) S x V Y)
    (car':∀x Y,Rd_entry_d x Y F'→BoundFactorCarrier (M:=M) S x V' Y)
    (trans:∀x Y,Rd_entry_d x Y F→M.TransitiveSet Y)
    (zero:∀x Y,Rd_entry_d x Y F→M.mem o Y)
    (sub:M.MemberSubset V V'):
    M.MemberSubset X X'∧∀f g,M.mem f X'→M.mem g X→GroundLarge G (fun x=>∃u v,Rd_entry_d x u f∧Rd_entry_d x v g∧M.mem u v)→
      ∃t,M.mem t X∧GroundLarge G (fun x=>∃v,Rd_entry_d x v f∧Rd_entry_d x v t):=by
  have incl x Y Y' (xy:Rd_entry_d x Y F) (xy':Rd_entry_d x Y' F'):M.MemberSubset Y Y':=by
    intro u uy
    obtain ⟨uv,p,T,pair,tc,la⟩:=(car x Y xy u).mp uy
    exact (car' x Y' xy' u).mpr ⟨sub u uv,p,T,pair,tc,la⟩
  have nest:M.MemberSubset X X':=by
    intro f fx
    obtain ⟨fn,law⟩:=(secs f).mp fx
    have ff':Fn0_d R V' f:=by
      have h:=fn0_function_l K fn
      refine ⟨?_,?_⟩
      · intro z zf
        obtain ⟨d,dd,y,yv,p,q,px,qxy,pz⟩:=fn.1 z zf
        exact ⟨d,dd,y,sub y yv,p,q,px,qxy,pz⟩
      · refine ⟨?_,?_⟩
        · intro x xr
          obtain ⟨y,yv,xy⟩:=fn.2.1 x xr
          exact ⟨y,sub y yv,xy⟩
        · intro x xr y yv z zv xy xz
          exact h.1.2 x y z xy xz
    refine (secs' f).mpr ⟨ff',fun x Y' y xy' xy=>?_⟩
    obtain ⟨Y,Yc,xY⟩:=ff.2.2 x ((fn0_function_l K fn).input_mem_of_pairMember xy)
    exact incl x Y Y' xY xy' y (law x Y y xY xy)
  refine ⟨nest,?_⟩
  intro f g fx gx large
  obtain ⟨p,pg,hit⟩:=large
  have pR:=pc.sub p (proper p pg)
  have ffun:=fn0_function_l K ((secs' f).mp fx).1
  have ov:M.mem o V:=by
    obtain ⟨x,xp⟩:=pc.nonempty p (proper p pg)
    obtain ⟨Y,_,xY⟩:=ff.2.2 x (pR x xp)
    exact ((car x Y xY o).mp (zero x Y xY)).1
  have inside x Y (xY:Rd_entry_d x Y F) (xp:M.mem x p):∃u,M.mem u Y∧Rd_entry_d x u f:=by
    obtain ⟨u,v,fu,gv,uv⟩:=hit x xp
    exact ⟨u,trans x Y xY v (((secs g).mp gx).2 x Y v xY gv) u uv,fu⟩
  obtainₛ (point) t,tf,tr := ⟪x∈R ↦ v∈V | (x∈p∧rd_entry0_sat_l(x,v,f))∨(x∉p∧v=o)⟫ using J
  case value =>
    intro x xr
    obtain ⟨Y,_,xY⟩:=ff.2.2 x xr
    by_cases xp:M.mem x p
    · obtain ⟨v,vY,xv⟩:=inside x Y xY xp
      exact ⟨v,((car x Y xY v).mp vY).1,.inl ⟨xp,xv⟩,
        fun y yes=>yes.elim (fun h=>ffun.1.2 x v y xv h.2) (fun h=>(h.1 xp).elim)⟩
    · exact ⟨o,ov,.inr ⟨xp,rfl⟩,fun y yes=>yes.elim (fun h=>(xp h.1).elim) (fun h=>h.2.symm)⟩
  have tx:M.mem t X:=(secs t).mpr ⟨fn0_of_function_l K tf,fun x Y v xY xv=>by
    rcases ((tr x v).mp xv).2 with ⟨xp,xf⟩|⟨_,rfl⟩
    · obtain ⟨u,uY,xu⟩:=inside x Y xY xp
      exact ffun.1.2 x u v xu xf ▸ uY
    · exact zero x Y xY⟩
  refine ⟨t,tx,p,pg,fun x xp=>?_⟩
  obtain ⟨v,_,xv⟩:=tf.2.2 x (pR x xp)
  rcases ((tr x v).mp xv).2 with ⟨_,xf⟩|⟨no,_⟩
  · exact ⟨v,xf,xv⟩
  · exact (no xp).elim

#print axioms zhu_nested_sections
end UltimateL.RouteCol
