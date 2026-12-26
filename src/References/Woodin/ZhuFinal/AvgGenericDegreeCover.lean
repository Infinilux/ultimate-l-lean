import AvgGenericMatrixDown

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M E:Structure.{0}} (Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 5000000

/-- The actual generic branch meets one old relative degree containing
    every disagreement real of EVERY pair of accepted condition stems.
    The old all-stem witness table is simply evaluated on the actual
    internal prefix matrix; its array is packed down by no-new-reals.
    No external sequence of representatives or degrees is selected. -/
theorem avg_generic_disagreement_cover (e:FullMap M E)
    {w R S D U F P L b C V:M.Domain}{G:M.Domain→Prop}{g:E.Domain}
    (real:Baire_d J w R)(real':Baire_d I (e.map w) (e.map R))
    (degrees:RelDegreeSpace R S D)(martin:RelMartin R S D U)
    (ult:Maximal_d (ℳ:=M) D U)(space:Fseq_space_d J w D F)
    (gen:Generic_d M P L P G)(bg:G b)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (gf:E.IsSetFunctionFromTo I g (e.map w) (e.map D))
    (fits:∀p t C,KPair_d M p t C→MathiasTree Z w F D U t C→
      (G p↔TreeFits (M:=E) (e.map F) g (e.map t) (e.map C)))
    (prod:M.IsCartesianProduct J C F F)(vf:M.IsSetFunctionFromTo J V C R):
    ∃d k,M.mem d D∧M.mem k w∧Rd_entry_d (e.map k) (e.map d) g∧
      ∀p q t u T H,G p→G q→KPair_d M p t T→KPair_d M q u H→
        ∀i x,KPair_d M i t u→Rd_entry_d i x V→M.mem x d:=by
  have space':=image_fseq_l Z ZE e.map e.inj e.full real.1 real'.1 space
  have prod':=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
  have vf':=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full vf
  obtain ⟨A,af,ar⟩:=avg_prefix_table ZE real'.1 space' gf
  obtain ⟨l,r,idx⟩:=kc_index_exists_l ZE real'.1
  obtain ⟨B,bf,read⟩:=avg_disagreement_matrix ZE real'.1 idx prod' af vf'
  obtain ⟨c,cr,down⟩:=avg_matrix_degree_bound Z ZE e (S:=S) real real' bf
  obtainₛ Acone,cone:=⟪d∈D | c∈d⟫
  have au:M.mem Acone U:=(martin Acone).mpr ⟨fun d da=>((cone d).mp da).1,c,cr,
    fun y yr d le deg=>(cone d).mpr ⟨(degrees d).mpr ⟨y,yr,deg⟩,(deg c).mpr ⟨cr,le⟩⟩⟩
  obtain ⟨W,dense,wr⟩:=prikry_hit_dense Z real.1 space ult pc order au
  obtain ⟨p,pg,pw⟩:=gen.meets b bg W (fun r rr=>dense.2 r rr.1 rr.2.1)
  obtain ⟨pp,t,T,pt,k,d,da,kd⟩:=(wr p).mp pw
  obtain ⟨t',T',pt',tr⟩:=(pc p).mp pp
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt pt'
  obtain ⟨n,nw,tf⟩:=(space t).mp tr.1
  have kw:=real.1.isOrdinal K |>.transitive n nw k (tf.input_mem_of_pairMember kd)
  have dD:=((cone d).mp da).1
  have cd:=((cone d).mp da).2
  have sub:=((fits p t T pt tr).mp pg).1
  have lift (a x h:M.Domain)(ax:Rd_entry_d a x h):Rd_entry_d (e.map a) (e.map x) (e.map h):=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 a x h).mp ax
  have dg:Rd_entry_d (e.map k) (e.map d) g:=by
    obtain ⟨v,vp,vt⟩:=lift k d t kd
    exact ⟨v,vp,sub v vt⟩
  have prefRead (p t T:M.Domain)(pg:G p)(pt:KPair_d M p t T):
      ∃i,Rd_entry_d (e.map i) (e.map t) A:=by
    obtain ⟨t',T',pt',tr⟩:=(pc p).mp (gen.proper p pg).1
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt pt'
    obtain ⟨i,iw,tf⟩:=(space t).mp tr.1
    have tf':=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full tf
    exact ⟨i,(ar (e.map i) (e.map t)).mpr
      ⟨e.mem.mpr iw,fn0_of_function_l KE tf',((fits p t T pt tr).mp pg).1⟩⟩
  refine ⟨d,k,dD,kw,dg,?_⟩
  intro p q t u T H pg qg pt qu i x pair ix
  obtain ⟨n,nt⟩:=prefRead p t T pg pt
  obtain ⟨m,mu⟩:=prefRead q u H qg qu
  obtain ⟨v,vw,vx⟩:=read (e.map n) (e.map m) (e.map t) (e.map u) (e.map i) (e.map x)
    nt mu (image_kpair_l e.map e.full pair) (lift i x V ix)
  obtain ⟨a,ar,ax,ac⟩:=down v (e.map x) vx
  obtain rfl:=e.inj ax
  obtain ⟨y,yr,deg⟩:=(degrees d).mp dD
  exact (deg _).mpr ⟨ar,rel_le_trans Z ac ((deg c).mp cd).2⟩

#print axioms avg_generic_disagreement_cover
end UltimateL.RouteCol.AvgTree
