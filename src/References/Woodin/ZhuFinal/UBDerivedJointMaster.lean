import UBDerivedMasterBoundUnion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
/-- One Prikry master simultaneously captures all old reals by small HOD forcing and exactly preserves every independently supplied countable cutoff. -/
theorem vp_prikry_joint_master {w R S U D F P L b o T₀ B₀ I₀ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ i,M.mem i S→M.IsOrdinal i)
    (degrees : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (space : Fseq_space_d J w D F)
    (order0 : Cond_order_d M P L P)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bp : M.mem b P) (oe : ∀x,¬M.mem x o) (of' : M.mem o F)
    (fo : Ob_d S F) (po : Ob_d S P) (lo : Ob_d S L) (bo : Ob_d S b)
    (seed : Seed (M:=M) S R T₀) (all : ∀ a,La_d T₀ a)
    (b₀f : M.IsSetFunctionFromTo J B₀ F I₀)
    (b₀c : ∀s α,Rd_entry_d s α B₀→M.IsOrdinal α∧
      ∃ E,M.IsSetFunctionFromTo J E w α∧M.IsSetSurjectiveOnto J E w α) :
    ∃ τ C p₀,Name_d M P τ∧PrikryStemName (M:=M) P b τ∧Ob_d S τ∧
      MathiasTree Z w F D U o C∧KPair_d M p₀ o C∧
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p₀→G b→
        let E := extension_l M Z P L P G
        let ZE := preserves_zf_l order0 Z gen
        ∃ (e : FullMap M E) (g T : E.Domain),
          (∀ i,E.IsOrdinal i→∃ j,e.map j=i) ∧
          Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map R) ∧
          Qval_d M P L P G τ g∧ KPair_d E T (e.map S) g ∧
          (∀ x,M.mem x R→VpCommonHODReal Z ZE e T w x) ∧
          ∀ p s V,G p→KPair_d M p s V→∀ α,Rd_entry_d s α B₀→
          ∀ O,KPair_d M O S s→∀ y,E.MemberSubset y (e.map α)→
          (Hb_d T y↔∃ Y,M.MemberSubset Y α∧Hb_d O Y∧e.map Y=y) := by
  have ult := relative_martin_maximal Z real ad degrees martin
  have cc := relative_martin_complete Z real dc degrees martin
  have ro := baire_is_ob Z (p:=S) real
  have so := ob_parameter_l Z S
  have do' := degree_space_is_ob Z ro so degrees
  have uo := degree_measure_is_ob Z ro so do' martin
  obtain ⟨B,I,bf,br⟩ := vp_stem_bound_table Z S real ad dc ord space degrees
  obtain ⟨BB,II,BBf,BBc,BA,BB₀⟩ :=
    vp_master_bound_union Z bf b₀f (fun s a sa=>(br s a sa).2) b₀c
  obtain ⟨τ,C,p₀,nt,law,to,ct,pair₀,master⟩ :=
    prikry_generic_hod_stack Z real.1 dc space ult cc order0 pc order bp oe of' BBf BBc fo do' uo po lo bo
  refine ⟨τ,C,p₀,nt,law,to,ct,pair₀,?_⟩
  intro G gen pG bg E ZE
  obtain ⟨em,checks,full,inj,ords⟩ := check_map_ordinals_l order0 Z gen bg
  let e : FullMap M E := ⟨em,inj,full⟩
  have on : ∀ i,E.IsOrdinal i→∃ j,e.map j=i := fun i oi=>by
    obtain ⟨j,_,eq⟩ := (ords i).mp oi
    exact ⟨j,eq⟩
  have real' := no_new_baire_of_bits Z ZE e real (no_new_subsets_ground_map Z real.1 dc space ult cc order0 gen pc order bg e checks)
  obtain ⟨g,gv⟩ := name_value_l (R:=L) (z:=P) (U:=G) nt
  obtain ⟨gf,fits⟩ := prikry_named_branch Z real.1 space ult order0 gen pc order bg e checks law gv
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨T,base⟩ := IE.total (e.map S) g
  refine ⟨e,g,T,on,real',gv,base,?_,?_⟩
  · intro x xr
    obtainₛ A,aa := ⟪d∈D | x∈d⟫
    have au : M.mem A U := (martin A).mpr ⟨fun d da=>((aa d).mp da).1,x,xr,
      fun y yr d le deg=>(aa d).mpr ⟨(degrees d).mpr ⟨y,yr,deg⟩,(deg x).mpr ⟨xr,le⟩⟩⟩
    obtain ⟨V,dense,dr⟩ := prikry_hit_dense Z real.1 space ult pc order au
    obtain ⟨p,pg,pv⟩ := gen.meets b bg V (fun r rr=>dense.2 r rr.1 rr.2.1)
    obtain ⟨pp,s,K',ps,i,d,da,id⟩ := (dr p).mp pv
    obtain ⟨s',K'',ps',st⟩ := (pc p).mp pp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
    obtain ⟨n,nw,sn⟩ := (space s).mp st.1
    obtain ⟨a,ai,sa⟩ := bf.2.2 s st.1
    obtain ⟨β,_,sβ⟩ := BBf.2.2 s st.1
    have aβ := BA s β a sβ sa
    obtain ⟨bound,oa,f,ff,fe⟩ := br s a sa
    obtain ⟨O,pair⟩ := J.total S s
    obtain ⟨q,pair'⟩ := IE.total (e.map O) g
    have ss := ((fits p s K' ps st).mp pg).1
    obtain ⟨l,z,H,ha,hl,hz,Hsub,capture⟩ :=
      vp_preserved_stem_real Z ZE e real ad dc ord space degrees st.1 sn
        ((real.1.isOrdinal K).mem nw) bound ⟨i,d,id,((aa d).mp da).2⟩ seed all on real' gf ss
        base pair pair'
        (fun B Bs Bo=>by
        obtain ⟨Y,_,Yh,eq⟩ := master G gen pG bg e checks g gv p s K' pg ps β sβ O pair q pair' B
          (fun v vy=>(image_subset_iff_l e.map e.inj e.full).mpr aβ v (Bs v vy)) Bo
        exact ⟨Y,(image_subset_iff_l e.map e.inj e.full).mp (eq.symm ▸ Bs),Yh,eq⟩)
    exact ⟨a,l,z,H,f,oa,ff,fe,ha,hl,hz,Hsub,capture⟩

  · intro p s V pg ps α sα O pair y ys
    obtain ⟨s',V',ps',st⟩ := (pc p).mp (gen.proper p pg).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
    obtain ⟨n,nw,sn⟩ := (space s).mp st.1
    obtain ⟨β,_,sβ⟩ := BBf.2.2 s st.1
    have αβ := BB₀ s β α sβ sα
    obtain ⟨q,pair'⟩ := IE.total (e.map O) g
    have sn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full sn
    have no' := (KP.kp_ord_image_l K (ZF.modelsKP ZE) e.map e.inj e.full).mp ((real.1.isOrdinal K).mem nw)
    have p0' := (image_kpair_iff_l K ZE.1 e.map e.inj e.full).mp pair
    have ss := ((fits p s V ps st).mp pg).1
    obtain ⟨po',qo,tq⟩ := vp_stem_parameters ZE base p0' pair' no' sn' gf ss
    constructor
    · intro yh
      obtain ⟨Y,_,Yh,eq⟩ := master G gen pG bg e checks g gv p s V pg ps β sβ O pair q pair' y
        (fun v vy=>(image_subset_iff_l e.map e.inj e.full).mpr αβ v (ys v vy))
        (ob_trans_l ZE tq (oa_bracket_l.mp (ha_oa_l yh)))
      exact ⟨Y,(image_subset_iff_l e.map e.inj e.full).mp (eq.symm ▸ ys),Yh,eq⟩
    · rintro ⟨Y,Yα,Yh,rfl⟩
      have so' := (ordered_pair_ob ZE base).1
      have ro' := baire_is_ob ZE (p:=T) real'
      obtain ⟨v,vpair⟩ := IE.total (e.map S) (e.map R)
      have vo := ob_pair_l ZE T so' ro' vpair
      have uo' := ob_trans_l ZE vo (seed_ob ZE vpair (vp_seed_image ZE Z e seed))
      exact vp_ground_hod_up Z ZE e on seed.transitive all uo' po' Yh

#print axioms vp_prikry_joint_master
end UltimateL.HODSeat.RelativeDegree.Vopenka
