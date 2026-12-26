import ColumnZhuLocalFrameRead
import ColumnDirectWitnessPickRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

def ZhuClassHas (e:FullMap M E)(R S o:M.Domain)(H a:E.Domain):Prop:=∃f,ZhuClassValue Z e R S o H f a

noncomputable def zhuClassModel {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H):Structure.{0} where
  Domain:={a:E.Domain // ZhuClassHas Z e R S o H a}
  mem a c:=E.mem a.val c.val
  nonempty:=by
    obtain ⟨t,frm⟩:=zhu_seed_section Z base.real base.ord
    obtain ⟨a,ta⟩:=zhu_class_value_exists Z ZE base frm.sec
    exact ⟨⟨a,t,ta⟩⟩

noncomputable def zhuClassMap {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H):FullMap (zhuClassModel Z ZE base) E:=
  ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,fun b c=>⟨fun ca=>by
    obtain ⟨f,fa⟩:=b.property
    obtain ⟨g,gc⟩:=zhu_class_transitive Z fa ca
    exact ⟨⟨c,g,gc⟩,ca,rfl⟩,fun ⟨a,ab,eq⟩=>eq▸ab⟩⟩

include Z ZE in
theorem zhu_class_common_functions {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    {n:Nat}(fs:Fin n→M.Domain)(sec:∀i,ZhuSection R S (fs i)):
    ∃V,∀i,Fn0_d R V (fs i):=by
  have supply i:=zhu_class_value_exists Z ZE base (sec i)
  let ss:Fin n→E.Domain:=fun i=>(supply i).choose
  obtain ⟨V,F,X,C,Q,h,B,sys,vals⟩:=zhu_class_common Z ZE base fs ss (fun i=>(supply i).choose_spec)
  exact ⟨V,fun i=>((sys.secs (fs i)).mp (sys.read.bounds (fs i) (ss i) (vals i)).1).1⟩

include Z ZE in
omit ZE in
theorem zhu_class_local_witness {e:FullMap M E} {w R S D b C μ P L o tsec G:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec)
    {n:Nat}{φ:Formula 1 (n+1)}(cl:φ.FreeClosed)(fs:Fin n→M.Domain)
    (_gp:E.mem (e.map G) H) (hit:∀x,M.mem x G→VpLocalTruth (.existsE φ) tsec fs x):
    ∃g,ZhuSection R S g∧∀x y,M.mem x G→Rd_entry_d x y g→VpLocalWitness φ tsec fs x y:=by
  let ψ:=vpWitnessPickSchema φ cl
  let ρ:=vpWitnessPickEnv G o tsec fs
  have read x y:ψ.denote ρ x y↔(M.mem x G∧VpLocalWitness φ tsec fs x y)∨(¬M.mem x G∧y=o):=
    vp_witness_pick_read Z cl G o tsec x y fs
  have supply x (_xr:M.mem x R):∃y,ψ.denote ρ x y:=by
    by_cases xG:M.mem x G
    · obtain ⟨y,yes⟩:=(vp_local_exists_read cl tsec fs x).mp (hit x xG)
      exact ⟨y,(read x y).mpr (.inl ⟨xG,yes⟩)⟩
    · exact ⟨o,(read x o).mpr (.inr ⟨xG,rfl⟩)⟩
  have loc x y (xr:M.mem x R)(yes:ψ.denote ρ x y):ZhuLocal S x y:=by
    rcases (read x y).mp yes with ⟨xG,yes'⟩|⟨nx,eq⟩
    · exact zhu_local_witness_local Z frm.read yes'
    · obtain ⟨T,seed⟩:=seed_exists Z S x
      exact ⟨T,seed,eq.symm ▸ la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members base.oe)⟩
  obtain ⟨g,gs,gr⟩:=zhu_collect_section Z base.real base.ord ψ ρ supply loc
  exact ⟨g,gs,fun x y xG xy=>((read x y).mp (gr x y xy)).elim And.right (fun h=>(h.1 xG).elim)⟩

include Z ZE in
theorem zhu_class_delta_los_model {e:FullMap M E} {w R S D b C μ P L o tsec:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (frm:ZhuLocalFrame R S tsec)
    {n:Nat}{φ:Formula 1 n}(de:φ.IsDelta0)(cl:φ.FreeClosed)
    (fs:Fin n→M.Domain)(ss:Fin n→(zhuClassModel Z ZE base).Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (ss i).val)
    (free:FreeVarId→(zhuClassModel Z ZE base).Domain):
    GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth φ tsec fs)↔
      Formula.satisfies (⟨ss,free⟩:Env (zhuClassModel Z ZE base) n) φ:=by
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  let j:=zhuClassMap Z ZE base
  refine (large_truth_congr (fun p pg=>body.sub p (base.gen.proper p pg).1)
    (fun x xr=>zhu_local_delta_ground Z frm xr de cl fs (fun i=>zhu_class_value_section Z (vals i)))).trans ?_
  exact (zhu_class_delta Z ZE base de cl fs (fun i=>(ss i).val) vals (fun i=>(free i).val)).trans
    (delta0_image_l j.map j.inj j.full de (⟨ss,free⟩:Env (zhuClassModel Z ZE base) n)).symm

include Z in
theorem zhu_class_local_witness_read {R S tsec d g:M.Domain}
    (frm:ZhuLocalFrame R S tsec)
    {n:Nat}{p:Formula 1 (n+1)}(cl:p.FreeClosed)(fs:Fin n→M.Domain)
    (fsec:∀i,ZhuSection R S (fs i))(gsec:ZhuSection R S g)(dr:M.mem d R):
    VpLocalTruth p tsec (fin_cases g fs) d↔∃y,Rd_entry_d d y g∧VpLocalWitness p tsec fs d y:=by
  obtain ⟨T,dt,tf,tr⟩:=zhu_local_frame_at Z frm dr
  have loc i y (dy:Rd_entry_d d y (fs i)):ZhuLocal S d y:=by
    obtain ⟨V,fn,lc⟩:=fsec i
    exact lc d y dy
  obtain ⟨V,fn,lc⟩:=gsec
  exact zhu_local_witness_truth Z cl fs frm.read tf dt loc (lc d)

#print axioms zhu_class_common_functions
#print axioms zhu_class_local_witness
#print axioms zhu_class_delta_los_model
#print axioms zhu_class_local_witness_read
end UltimateL.RouteCol
