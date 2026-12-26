import ColumnLCFDGoodTuple
import ColumnLCFDActualStrongSourceExt
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem tuple_bit_table {w R z o X:M.Domain}
    (real:Baire_d I w R) (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o):
    ∃r,M.mem r R∧∀k,M.mem k w→(Rd_entry_d k z r↔M.mem k X):=by
  obtainₛ (point) r,rf,rr:=⟪k∈w ↦ v∈w | (k∈X∧v=z)∨(k∉X∧v=o)⟫ using I
  case value =>
    intro k kw
    by_cases kx:M.mem k X
    · refine ⟨z,zw,.inl ⟨kx,rfl⟩,?_⟩
      rintro v (⟨_,eq⟩|⟨nx,_⟩)
      · exact eq.symm
      · exact (nx kx).elim
    · refine ⟨o,ow,.inr ⟨kx,rfl⟩,?_⟩
      rintro v (⟨kx',_⟩|⟨_,eq⟩)
      · exact (kx kx').elim
      · exact eq.symm
  refine ⟨r,(real.2 r).mpr rf,fun k kw=>(rr k z).trans ⟨?_,fun kx=>⟨kw,.inl ⟨kx,rfl⟩⟩⟩⟩
  rintro ⟨_,⟨kx,_⟩|⟨_,eq⟩⟩
  · exact kx
  · exact (ne eq).elim

theorem tuple_diagram_exists {w R Ar J z o F G c:M.Domain}
    (real:Baire_d I w R) (_prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o) (ff:M.IsSetFunctionFromTo I F w c) (gf:M.IsSetFunctionFromTo I G w c):
    ∃eq lt,M.mem eq R∧M.mem lt R∧LCTupleDiagram (M:=M) w Ar J z F G eq lt:=by
  obtainₛ X,xr:=⟪k∈w | ∃i∈w,∃j∈w,∃p α β,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,J)∧
    rd_entry0_sat_l(i,α,F)∧rd_entry0_sat_l(j,β,G)∧α=β⟫
  obtainₛ Y,yr:=⟪k∈w | ∃i∈w,∃j∈w,∃p α β,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,J)∧
    rd_entry0_sat_l(i,α,F)∧rd_entry0_sat_l(j,β,G)∧α∈β⟫
  obtain ⟨eq,er,eqr⟩:=tuple_bit_table C (X:=X) real zw ow ne
  obtain ⟨lt,lr,ltr⟩:=tuple_bit_table C (X:=Y) real zw ow ne
  refine ⟨eq,lt,er,lr,?_⟩
  intro i iw j jw p k α β pair pk ia jb
  have kw:=inj.1.output_mem_of_pairMember pk
  refine ⟨(eqr k kw).trans ⟨?_,fun eq=>(xr k).mpr ⟨kw,i,iw,j,jw,p,α,β,pair,pk,ia,jb,Z.1.eq_of_same_members _ _ eq⟩⟩,
    (ltr k kw).trans ⟨?_,fun ab=>(yr k).mpr ⟨kw,i,iw,j,jw,p,α,β,pair,pk,ia,jb,ab⟩⟩⟩
  · intro kx
    obtain ⟨_,i',iw',j',jw',p',α',β',pair',pk',ia',jb',eq⟩:=(xr k).mp kx
    obtain rfl:=inj.2 p p' k pk pk'
    obtain ⟨rfl,rfl⟩:=I.injective pair pair'
    obtain rfl:=ff.1.2 i α α' ia ia'
    obtain rfl:=gf.1.2 j β β' jb jb'
    exact eq ▸ fun _=>Iff.rfl
  · intro ky
    obtain ⟨_,i',iw',j',jw',p',α',β',pair',pk',ia',jb',ab⟩:=(yr k).mp ky
    obtain rfl:=inj.2 p p' k pk pk'
    obtain ⟨rfl,rfl⟩:=I.injective pair pair'
    obtain rfl:=ff.1.2 i α α' ia ia'
    obtain rfl:=gf.1.2 j β β' jb jb'
    exact ab

include C in
theorem tuple_diagram_compare {w Ar J z F G F' G' eq lt i j α β α' β':M.Domain}
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (iw:M.mem i w) (jw:M.mem j w)
    (l:LCTupleDiagram (M:=M) w Ar J z F G eq lt) (r:LCTupleDiagram (M:=M) w Ar J z F' G' eq lt)
    (ia:Rd_entry_d i α F) (jb:Rd_entry_d j β G) (ia':Rd_entry_d i α' F') (jb':Rd_entry_d j β' G'):
    (α=β↔α'=β')∧(M.mem α β↔M.mem α' β'):=by
  obtain ⟨p,pa⟩:=I.total i j
  obtain ⟨k,kw,pk⟩:=inj.1.2.2 p ((prod p).mpr ⟨i,iw,j,jw,pa⟩)
  obtain ⟨a,b⟩:=l i iw j jw p k α β pa pk ia jb
  obtain ⟨a',b'⟩:=r i iw j jw p k α' β' pa pk ia' jb'
  exact ⟨⟨fun eq=>Z.1.eq_of_same_members _ _ (a'.mp (a.mpr (eq ▸ fun _=>Iff.rfl))),
    fun eq=>Z.1.eq_of_same_members _ _ (a.mp (a'.mpr (eq ▸ fun _=>Iff.rfl)))⟩,b.symm.trans b'⟩

noncomputable def lcfd_extender_tests:List Lr_formula:=[
  ⟨4,tuple_compare_formula,tuple_compare_closed⟩,
  ⟨4,proxy_anchor_formula,proxy_anchor_closed⟩,
  ⟨4,proxy_sign_formula,proxy_sign_closed⟩]

/-- Generic invocation of the *already installed* one fixed query deck,
    returning literal local satisfaction, not an extra reflection axiom. -/
theorem gx_installed_query {w R θ Ar J Pack D c v Tfin z o:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (ct:M.mem c θ) (vr:M.mem v R) (space:Fseq_space_d I w w Tfin)
    (φ:Formula 1 4)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,k,D].get i,fun _=>D⟩:Env M 4) φ))
    (truth:Formula.satisfies (⟨fun i=>[v,T.H,c,D].get i,fun _=>D⟩:Env M 4) φ):
    ∃B,LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        Formula.satisfies (⟨fun j=>[v,s.pre,s.c,D].get j,fun _=>D⟩:Env M 4) φ:=by
  obtain ⟨q,qr,read⟩:=deck v vr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have rq:LCQuery (M:=M) T.Q T.H c r:=(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr truth⟩)⟩
  obtainₛ B,br:=⟪i∈T.len | ∃e c0 U,LCAt(T.H,i,e,c0,U)∧r∈U⟫
  have bs:M.MemberSubset B T.len:=fun i ib=>((br i).mp ib).1
  refine ⟨B,gx_reflection_large C T real prod inj ct space rr rq bs
    (fun i ii e b U at' ru=>(br i).mpr ⟨ii,e,b,U,at',ru⟩),?_⟩
  intro i ib s
  obtain ⟨e,c0,U,at',ru⟩:=((br i).mp ib).2
  obtain ⟨_,_,ue⟩:=stamped_at_unique C T.hf.1 at' s.at'
  have qr':LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp ((s.query r).mp (ue ▸ ru)).2).2.2.2
  exact (read s.pre s.c (fixed_prefix_in C T (bs i ib) s) s.cθ).mp ((T.base ..).mp qr').2.2.2

#print axioms tuple_bit_table
#print axioms tuple_diagram_exists
#print axioms tuple_diagram_compare
#print axioms gx_installed_query
end UltimateL.RouteCol.LCFD
