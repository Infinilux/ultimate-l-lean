import ColumnPresentedDiagram
import UBOrdinalFiniteTable
import UBOrdinalRecordDecode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 2500000

include Z W in
theorem vp_ordinal_collapse_pull {B L:N.Domain} {C F:M.Domain}
    (top:Wc_iso_d (e.map B) (e.map L) C F) :
    ∃ C' F',Wc_iso_d B L C' F'∧e.map C'=C∧e.map F'=F := by
  have entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have wfD : Wf_rel_d B L := by
    rintro A subA ⟨a,ha⟩
    have sub' : M.MemberSubset (e.map A) (e.map B) := (image_subset_iff_l e.map e.inj e.full).mpr subA
    obtain ⟨t,ht,min⟩ := top.well_founded_l K (e.map A) sub' ⟨e.map a,e.mem.mpr ha⟩
    obtain ⟨u,hu,rfl⟩ := (e.full A t).mp ht
    exact ⟨u,hu,fun p hp pr => min (e.map p) (e.mem.mpr hp) ((entry p u L).mp pr)⟩
  have extD : Wc_ext_d B L := by
    intro a ha d hd agree
    apply e.inj
    apply top.extensional_l Z.1 (e.map a) (e.mem.mpr ha) (e.map d) (e.mem.mpr hd)
    intro t ht
    obtain ⟨k,hk,rfl⟩ := (e.full B t).mp ht
    exact (entry k a L).symm.trans ((agree k hk).trans (entry k d L))
  obtain ⟨Y,G,collapse⟩:=wc_iso_exists_l (ZF.modelsKP W) (ZF.separates_l W) wfD extD
  let ρ:Env N 4:=⟨fun i=>[B,L,Y,G].get i,fun _=>B⟩
  have im:Wc_iso_d (e.map B) (e.map L) (e.map Y) (e.map G):=
    (wc_iso_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e.map e.inj e.full (wc_iso_delta_l ..) ρ).mp
        ((wc_iso_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr collapse))
  have eqG:=im.graph_unique_l Z top
  have eqY:e.map Y=C:=Z.1.eq_of_same_members _ _ fun x=>by
    constructor
    · intro hx
      obtain ⟨i,ib,ix⟩:=im.onto x hx
      exact (fn0_function_l K top.function).output_mem_of_pairMember (eqG ▸ ix)
    · intro xc
      obtain ⟨i,ib,ix⟩:=top.onto x xc
      exact (fn0_function_l K im.function).output_mem_of_pairMember (eqG.symm ▸ ix)
  exact ⟨Y,G,collapse,eqY,eqG⟩

include Z W in
theorem vp_ordinal_diagram_pull {η D E:N.Domain} {B L C F:M.Domain}
    (mod:VpDiagram (e.map η) (e.map D) (e.map E) B L C F) :
    ∃ C' :N.Domain,e.map C'=C := by
  obtainₛ B',diag:=⟪i∈η | rd_entry0_sat_l(i,i,D)⟫ using I
  obtainₛ L',_rel,edge:=⟪i,j∈B' | rd_entry0_sat_l(i,j,E)⟫ using I
  have entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have eb:e.map B'=B:=Z.1.eq_of_same_members _ _ fun a=>by
    constructor
    · intro ab
      obtain ⟨i,ib,rfl⟩:=(e.full B' a).mp ab
      exact (mod.1 _).mpr ⟨e.mem.mpr ((diag i).mp ib).1,(entry i i D).mp ((diag i).mp ib).2⟩
    · intro ab
      obtain ⟨i,it,rfl⟩:=(e.full η a).mp ((mod.1 a).mp ab).1
      exact e.mem.mpr ((diag i).mpr ⟨it,(entry i i D).mpr ((mod.1 _).mp ab).2⟩)
  have rel : ∀a b,Rd_entry_d a b (e.map L')↔Rd_entry_d a b L:=by
    intro a b
    constructor
    · intro ab
      obtain ⟨i,j,ij,ei,ej⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ab
      obtain rfl:=ei
      obtain rfl:=ej
      obtain ⟨ib,jb,ij'⟩:=(edge i j).mp ij
      exact (mod.2.1 _ _).mpr ⟨eb▸e.mem.mpr ib,eb▸e.mem.mpr jb,(entry i j E).mp ij'⟩
    · intro ab
      obtain ⟨ab',bb',ace⟩:=(mod.2.1 a b).mp ab
      obtain ⟨i,ib,rfl⟩:=(e.full B' a).mp (eb.symm ▸ ab')
      obtain ⟨j,jb,rfl⟩:=(e.full B' b).mp (eb.symm ▸ bb')
      exact (entry i j L').mp ((edge i j).mpr ⟨ib,jb,(entry i j E).mpr ace⟩)
  have iso:Wc_iso_d (e.map B') (e.map L') C F:=by
    rw [eb]
    refine ⟨mod.2.2.transitive,mod.2.2.function,mod.2.2.onto,mod.2.2.injective,?_⟩
    intro a ab b bb x xc y yc ax by'
    exact (rel a b).trans (mod.2.2.member a ab b bb x xc y yc ax by')
  obtain ⟨C',_,_,ce,_⟩:=vp_ordinal_collapse_pull Z W e iso
  exact ⟨C',ce⟩

/-- A single true set of ordinal codes recovers ANY actual wellorderable
transitive set, hence all its members, in every relative model containing
that packet. No exterior well-foundedness or representative selector. -/
theorem vp_ordinal_packet_transitive {η C:M.Domain}
    (ord:M.IsOrdinal η) (ct:M.TransitiveSet C) (small:M.CardinalLessOrEqual J C η) :
    ∃ P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x T,Seed (M:=M) P x T→La_d T C := by
  obtain ⟨V,prod⟩:=ZF.exists_cartesianProduct Z J η η
  obtainₛ X,pow:=⟪𝒫(V)⟫
  obtain ⟨D,E,B,L,F,dx,ex,mod⟩:=vp_diagram_exists Z prod pow ct small
  have shape {A} (ax:M.mem A X) a (aa:M.mem a A):
      ∃ i j,M.mem i η∧M.mem j η∧KPair_d M a i j:=by
    obtain ⟨i,ih,j,jh,p⟩:=(prod a).mp ((pow A).mp ax a aa)
    exact ⟨i,j,ih,jh,p⟩
  have total {A} (ax:M.mem A X) a (aa:M.mem a A):∃ c,PairRecord Z a c:=by
    obtain ⟨i,j,it,jt,p⟩:=shape ax a aa
    obtain ⟨c,_,code⟩:=pair_record_exists Z (ord.mem it) (ord.mem jt) p
    exact ⟨c,code⟩
  obtain ⟨D',od,dl⟩:=pair_rel_code_exists Z (total dx)
  obtain ⟨E',oe,el⟩:=pair_rel_code_exists Z (total ex)
  let rows:Fin 2→M.Domain:=fun i=>[D',E'].get i
  obtain ⟨P,H,n,bnd,po,nn,on,ob,hh,hf,hd,row,code⟩:=
    ordinal_finite_table Z rows (Fin.cases (show ∀ a,M.mem a (rows 0)→M.IsOrdinal a from od) (Fin.cases (show ∀ a,M.mem a (rows 1)→M.IsOrdinal a from oe) (fun i=>i.elim0)))
  refine ⟨P,po,fun x T t=>?_⟩
  let N:=relativeModel Z T
  let W:=la_model_zf_l T Z t.transitive
  let i:=la_inner_l Z t.transitive
  let e:FullMap N M:=⟨Subtype.val,i.inj,i.full⟩
  let p:N.Domain:=⟨P,t.contains_left Z⟩
  let a:N.Domain:=⟨η,la_ordinal_l T (ZF.models_kpi_l Z) t.transitive ord⟩
  have oa:N.IsOrdinal a:=(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr ord
  obtain ⟨H₀,n₀,r,_,_,_,_,_,_,_,eq⟩:=ordinal_finite_table_decode Z W e i (C:=p) nn on ob hh hf hd row code
  obtain ⟨D₀,de,_⟩:=pair_rel_decode Z W e (C:=r 0) oa (shape dx) ((eq 0).symm▸dl)
  obtain ⟨E₀,ee,_⟩:=pair_rel_decode Z W e (C:=r 1) oa (shape ex) ((eq 1).symm▸el)
  have m:VpDiagram (e.map a) (e.map D₀) (e.map E₀) B L C F:=by
    rw [de,ee];exact mod
  obtain ⟨C₀,ce⟩:=vp_ordinal_diagram_pull Z W e m
  exact ce▸C₀.property

#print axioms vp_ordinal_collapse_pull
#print axioms vp_ordinal_diagram_pull
#print axioms vp_ordinal_packet_transitive
end UltimateL.RouteCol

