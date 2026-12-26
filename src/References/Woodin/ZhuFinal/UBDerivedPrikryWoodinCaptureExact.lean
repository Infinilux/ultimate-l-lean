import UBDerivedWoodinClockJoin
import ColumnVpPrikryStack
import ColumnPrikryBaire
import YesMetaZFC.Model.Forcing.Ground.Ordinals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
/-- The existing inverse-collapse capture and the actual local Woodin
clock use one and the same Prikry master. The clock table is
an actual ground function of finite stems and counted ordinals. -/
theorem vp_prikry_small_generics_woodins_exact {w R S U D F P L b o T₀ H I₀ : M.Domain}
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
    (hf : M.IsSetFunctionFromTo J H F I₀)
    (clocks : ∀s a,Rd_entry_d s a H→M.IsOrdinal a∧
      ∃ f,M.IsSetFunctionFromTo J f w a∧M.IsSetSurjectiveOnto J f w a) :
    ∃ τ C p₀,Name_d M P τ∧PrikryStemName (M:=M) P b τ∧Ob_d S τ∧
      MathiasTree Z w F D U o C∧KPair_d M p₀ o C∧
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p₀→G b→
        let E := extension_l M Z P L P G
        let ZE := preserves_zf_l order0 Z gen
        ∃ (e : FullMap M E) (g T : E.Domain),
          (∀ i,E.IsOrdinal i→∃ j,e.map j=i) ∧
          (∀a,Gval_d M P L P G a (e.map a))∧
          Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map R) ∧
          Qval_d M P L P G τ g∧ KPair_d E T (e.map S) g ∧
          E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) g (e.map w) (e.map D)∧
          (∀p s V,KPair_d M p s V→MathiasTree Z w F D U s V→(G p↔TreeFits (M:=E) (e.map F) g (e.map s) (e.map V)))∧
          (∀ x,M.mem x R→VpCommonHODReal Z ZE e T w x)∧
          ∀ p s V,G p→KPair_d M p s V→∀ a,Rd_entry_d s a H→
            ∀ O,KPair_d M O S s→∀ δ : (hb_model_l Z O).Domain,δ.val=a→
              Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z O))) δ→
              ∃ δ' : (hb_model_l ZE T).Domain,δ'.val=e.map a∧
                Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ' := by
  have ult := relative_martin_maximal Z real ad degrees martin
  have cc := relative_martin_complete Z real dc degrees martin
  have ro := baire_is_ob Z (p:=S) real
  have so := ob_parameter_l Z S
  have do' := degree_space_is_ob Z ro so degrees
  have uo := degree_measure_is_ob Z ro so do' martin
  obtain ⟨B,I,bf,br⟩ := vp_stem_bound_table Z S real ad dc ord space degrees
  obtain ⟨K₀,V₀,kf,kbounds,left,right⟩ := vp_joint_stem_clock Z bf hf
    (fun s a sa=>(br s a sa).2) clocks
  obtain ⟨τ,C,p₀,nt,law,to,ct,pair₀,master⟩ :=
    prikry_generic_hod_stack Z real.1 dc space ult cc order0 pc order bp oe of' kf
      kbounds fo do' uo po lo bo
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
  have grd a : Gval_d M P L P G a (e.map a) := by
    obtain ⟨τ,ct,_,_⟩:=zf_check_l M Z (gen.proper b bg).1 a
    exact ⟨b,τ,bg,ct,checks a τ ct⟩
  refine ⟨e,g,T,on,grd,real',gv,base,gf,fits,?_,?_⟩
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
    obtain ⟨κ,_,sk⟩ := kf.2.2 s st.1
    have low := (image_subset_iff_l e.map e.inj e.full).mpr (left s a κ sa sk)
    obtain ⟨bound,oa,f,ff,fe⟩ := br s a sa
    obtain ⟨O,pair⟩ := J.total S s
    obtain ⟨q,pair'⟩ := IE.total (e.map O) g
    have ss := ((fits p s K' ps st).mp pg).1
    obtain ⟨l,z,H,ha,hl,hz,Hsub,capture⟩ :=
      vp_preserved_stem_real Z ZE e real ad dc ord space degrees st.1 sn
        ((real.1.isOrdinal K).mem nw) bound ⟨i,d,id,((aa d).mp da).2⟩ seed all on real' gf ss
        base pair pair'
        (fun B Bs Bo=>by
        obtain ⟨B₀,_,Bh,Be⟩ := master G gen pG bg e checks g gv p s K' pg ps κ sk O pair q pair' B
          (fun y hy=>low y (Bs y hy)) Bo
        exact ⟨B₀,(image_subset_iff_l e.map e.inj e.full).mp (Be.symm ▸ Bs),Bh,Be⟩)
    exact ⟨a,l,z,H,f,oa,ff,fe,ha,hl,hz,Hsub,capture⟩
  
  · intro p s V pg ps a sa O pair δ eq wd
    obtain ⟨s',C',ps',st⟩ := (pc p).mp (gen.proper p pg).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
    obtain ⟨n,nw,sn⟩ := (space s).mp st.1
    obtain ⟨κ,_,sk⟩ := kf.2.2 s st.1
    have low := (image_subset_iff_l e.map e.inj e.full).mpr (right s a κ sa sk)
    obtain ⟨q,qp⟩ := IE.total (e.map O) g
    have ss := ((fits p s V ps st).mp pg).1
    obtain ⟨δ',deq,wd'⟩ := vp_preserved_stem_woodin Z ZE e seed all on real' sn
      ((real.1.isOrdinal K).mem nw) gf ss base pair qp
      (δ:=δ) (fun B Bs Bo=>by
        obtain ⟨B₀,_,Bh,Be⟩ := master G gen pG bg e checks g gv p s V pg ps κ sk O pair q qp B
          (fun y hy=>low y (eq ▸ Bs y hy)) Bo
        exact ⟨B₀,(image_subset_iff_l e.map e.inj e.full).mp (Be.symm ▸ Bs),Bh,Be⟩) wd
    exact ⟨δ',deq.trans (congrArg e.map eq),wd'⟩

#print axioms vp_prikry_small_generics_woodins_exact
end UltimateL.HODSeat.RelativeDegree.Vopenka
