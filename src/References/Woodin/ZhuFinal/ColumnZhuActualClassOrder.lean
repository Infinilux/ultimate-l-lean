import ColumnZhuClassOrderCoverage
import ColumnZhuRelativeGoodCoverage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem zhu_actual_local_order_truth {w R A S tsec y Λ P Q C F T NP one cr cd:M.Domain}
    (frm:ZhuLocalFrame R S tsec)(real:Baire_d J w R)(yr:M.mem y R)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (source:ZhuGoodOrderSource Z w R A NP one C F T cr cd)
    (frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(words:Fseq_space_d J w C F)(tree:Tree_d F T)
    (same:∀r,M.mem r R→(RelLe S r y↔RelLe A r y))
    (pins:∀U,Seed (M:=M) S y U→La_d U w∧La_d U Λ∧La_d U P∧La_d U Q∧La_d U C∧La_d U F∧La_d U T∧La_d U NP∧La_d U one)
    (fs:Fin 9→M.Domain)(secs:∀i,ZhuSection R S (fs i))
    (entries:∀i,Rd_entry_d y ([w,NP,one,C,F,T,cr,cd,y].get i) (fs i)):
    VpLocalTruth zhuOrderCoverage9 tsec fs y:=by
  obtain ⟨U,dt,tf,tr⟩:=zhu_local_frame_at Z frm yr
  have seed:=frm.read y U dt
  obtain ⟨u,ur,ok⟩:=zhu_relative_good_coverage Z real yr ord seed source frame words tree same (pins U seed)
  have loc i v (dv:Rd_entry_d y v (fs i)):ZhuLocal S y v:=by
    obtain ⟨V,fn,lc⟩:=secs i
    exact lc y v dv
  exact (zhu_local_truth_read Z zhuOrderCoverage9_closed frm.read tf dt loc tr).mpr
    ⟨u,fun i=>(ur i).symm▸entries i,(zhuOrderCoverage9_read (la_model_zf_l U Z seed.transitive) _).mpr ok⟩

include Z ZE in
/-- Genuine local good-order source plus the actual maximal
augmentation cone supplies the complete rank-coverage formula in
the literal forcing-relative L(U,r). No rank sections selected. -/
theorem zhu_actual_class_order_coverage {e:FullMap M E}
    {w R A S D b C μ P L o tsec fS fi Λ P₀ Q C₀ F V NP one cr cd:M.Domain}
    {H U r T ω C' F' V' NP' one' cr' cd':E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (source:ZhuGoodOrderSource Z w R A NP one C₀ F V cr cd)
    (frame:ZhuGlobalCertFrame Z w Λ P₀ Q C₀ cr cd)
    (words:Fseq_space_d J w C₀ F)(tree:Tree_d F V)
    (largeCone:GroundLarge (fun p=>E.mem (e.map p) H) (fun y=>∀s,M.mem s R→(RelLe S s y↔RelLe A s y)))
    (pins:∀y W,M.mem y R→Seed (M:=M) S y W→
      La_d W w∧La_d W Λ∧La_d W P₀∧La_d W Q∧La_d W C₀∧La_d W F∧La_d W V∧La_d W NP∧La_d W one)
    (fs:Fin 9→M.Domain)
    (const:∀i:Fin 8,FactorConst R ([w,NP,one,C₀,F,V,cr,cd].get i) (fs i.castSucc))
    (identity:fs 8=fi)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,NP',one',C',F',V',cr',cd',r].get i)):
    ∃seed:Seed (M:=E) U r T,∃s:Fin 9→(relativeModel ZE T).Domain,
      (∀i,(s i).val=([ω,NP',one',C',F',V',cr',cd',r].get i))∧
      ZhuOrderCoverage (la_model_zf_l T ZE seed.transitive) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8):=by
  obtain ⟨p,pg,con⟩:=largeCone
  have large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuOrderCoverage9 tsec fs):=by
    refine ⟨p,pg,fun y yp=>?_⟩
    have yr:=((base.pc p).mp (base.gen.proper p pg).1).1 y yp
    have sec i:=zhu_class_value_section Z (vals i)
    have ent (i:Fin 9):Rd_entry_d y ([w,NP,one,C₀,F,V,cr,cd,y].get i) (fs i):=by
      refine Fin.lastCases ?_ (fun k=>?_) i
      · change Rd_entry_d y y (fs 8)
        rw [identity]
        exact (fic y y).mpr ⟨yr,rfl⟩
      · have eq:([w,NP,one,C₀,F,V,cr,cd,y]:List M.Domain).get k.castSucc=
            ([w,NP,one,C₀,F,V,cr,cd]:List M.Domain).get k:=
          Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
            (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))) k
        rw [eq]
        exact (factor_const_read Z (const k) y _).mpr ⟨yr,rfl⟩
    exact zhu_actual_local_order_truth Z frm base.real yr ord source frame words tree (con y yp) (fun W seed=>pins y W yr seed) fs sec ent
  exact zhu_class_order_coverage Z ZE base frm all fc fic cv xv tv fs _ vals large

#print axioms zhu_actual_local_order_truth
#print axioms zhu_actual_class_order_coverage
end UltimateL.RouteCol
