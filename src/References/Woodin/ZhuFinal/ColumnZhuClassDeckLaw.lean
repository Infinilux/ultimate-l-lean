import ColumnZhuActualClassDeck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

set_predicate ZhuBasicDeckLaw / zhuBasicDeckLaw_m (w F T NP one) in M using J :=
  ⟪YesMetaZFC.SetTheory.Descriptive.Npair_d(w,NP)∧Tree_d(F,T)∧one∈w∧∃u,u∈one⟫

noncomputable def zhuBasicDeckLaw5:Formula 1 5:=
  zhuBasicDeckLaw_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

theorem zhuBasicDeckLaw5_closed:zhuBasicDeckLaw5.FreeClosed:=
  zhuBasicDeckLaw_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

include Z in
theorem zhuBasicDeckLaw5_read (ρ:Env M 5):
    Formula.satisfies ρ zhuBasicDeckLaw5↔ZhuBasicDeckLaw Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4):=
  zhuBasicDeckLaw_sat_l Z Z.1 ρ ..

include Z ZE in
theorem zhu_class_basic_deck_law {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi F V NP one:M.Domain}{H U r T ω F' V' NP' one':E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)(frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)(xv:ZhuClassValue Z e R S o H fi r)(tv:ZhuClassValue Z e R S o H tsec T)
    (law:ZhuBasicDeckLaw Z w F V NP one)
    (fs:Fin 5→M.Domain)(const:∀i,FactorConst R ([w,F,V,NP,one].get i) (fs i))
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) ([ω,F',V',NP',one'].get i)):
    ZhuBasicDeckLaw ZE ω F' V' NP' one':=by
  obtain ⟨p,pg⟩:=base.gen.inhabited
  have large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuBasicDeckLaw5 tsec fs):=by
    refine ⟨p,pg,fun y yp=>?_⟩
    have yr:=((base.pc p).mp (base.gen.proper p pg).1).1 y yp
    obtain ⟨L₀,dt,tf,tr⟩:=zhu_local_frame_at Z frm yr
    have seed:=frm.read y L₀ dt
    let N:=relativeModel Z L₀
    let W:=la_model_zf_l L₀ Z tr
    let I:=kp_pair_l (ZF.modelsKP W)
    let j:FullMap N M:=⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
    have loc i v (dv:Rd_entry_d y v (fs i)):ZhuLocal S y v:=by
      obtain ⟨A,fn,lc⟩:=zhu_class_value_section Z (vals i)
      exact lc y v dv
    have en i:Rd_entry_d y ([w,F,V,NP,one].get i) (fs i):=(factor_const_read Z (const i) y _).mpr ⟨yr,rfl⟩
    let s:Fin 5→N.Domain:=fun i=>⟨[w,F,V,NP,one].get i,(zhu_local_read Z seed).mp (loc i _ (en i))⟩
    have np:Npair_d I (s 0) (s 3):=vp_npair_reflect W Z j law.1
    have tree:Tree_d (s 1) (s 2):=(vp_tree_image_iff j).mpr law.2.1
    have low:ZhuBasicDeckLaw W (s 0) (s 1) (s 2) (s 3) (s 4):=by
      obtain ⟨u,hu⟩:=law.2.2.2
      obtain ⟨u₀,hu₀,_⟩:=(j.full (s 4) u).mp hu
      exact ⟨np,tree,law.2.2.1,u₀,hu₀⟩
    exact (zhu_local_truth_read Z zhuBasicDeckLaw5_closed frm.read tf dt loc tr).mpr
      ⟨s,en,(zhuBasicDeckLaw5_read W _).mpr low⟩
  obtain ⟨seed,iff'⟩:=zhu_class_relative_truth Z ZE base frm all fc fic cv xv tv
    zhuBasicDeckLaw5 zhuBasicDeckLaw5_closed fs _ vals
  obtain ⟨s,sr,yes⟩:=iff'.mp large
  let N:=relativeModel ZE T
  let W:=la_model_zf_l T ZE seed.transitive
  let j:FullMap N E:=⟨Subtype.val,(la_inner_l ZE seed.transitive).inj,(la_inner_l ZE seed.transitive).full⟩
  have localLaw:ZhuBasicDeckLaw W (s 0) (s 1) (s 2) (s 3) (s 4):=(zhuBasicDeckLaw5_read W _).mp yes
  have out:ZhuBasicDeckLaw ZE (j.map (s 0)) (j.map (s 1)) (j.map (s 2)) (j.map (s 3)) (j.map (s 4)):=by
    obtain ⟨u,hu⟩:=localLaw.2.2.2
    exact ⟨zhu_npair_image W ZE j localLaw.1,image_tree_l j.map j.inj j.full localLaw.2.1,
      j.mem.mpr localLaw.2.2.1,j.map u,j.mem.mpr hu⟩
  have r0:j.map (s 0)=ω:=sr 0
  have r1:j.map (s 1)=F':=sr 1
  have r2:j.map (s 2)=V':=sr 2
  have r3:j.map (s 3)=NP':=sr 3
  have r4:j.map (s 4)=one':=sr 4
  rw [r0,r1,r2,r3,r4] at out
  exact out

#print axioms zhuBasicDeckLaw5_read
#print axioms zhu_class_basic_deck_law
end UltimateL.RouteCol
