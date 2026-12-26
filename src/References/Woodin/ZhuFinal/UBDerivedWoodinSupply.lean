import UBDerivedWoodinCofinalProduct
import UBDerivedLevyHartogs
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 3500000

include Z ZE in
/-- All source hypotheses are the literal original ground, the
actual joint master and the exact local 5.43 hypothesis. The output
is the previously needed VpHODCollapseSupply, now with genuine
Woodin cardinals in the common final HOD. -/
theorem vp_cofinal_stem_woodin_supply (e : FullMap M E)
    {w R S D F U G₀ B₀ H lam P L b T₀ : M.Domain} {g T : E.Domain} {G : M.Domain→Prop}
    (real : Baire_d J w R) (ad : AD_d J)
    (hart : M.IsHartogsNumber J lam w)
    (degrees : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (space : Fseq_space_d J w D F)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (graph : VpFirstGraph Z S D B₀ G₀)
    (hf : M.IsSetFunctionFromTo J H F lam)
    (hr : ∀s a,Rd_entry_d s a H↔M.mem s F∧VpStemClockMin Z S w G₀ s lam a)
    (loc : VpLocalWoodinSupply Z w S G₀ D F U lam)
    (Ho : Ob_d S H)
    (seed : Seed (M:=M) S R T₀) (all : ∀a,La_d T₀ a)
    (ords : ∀i,E.IsOrdinal i→∃j,e.map j=i)
    (real' : Baire_d I (e.map w) (e.map R))
    (base : KPair_d E T (e.map S) g)
    (gf : E.IsSetFunctionFromTo I g (e.map w) (e.map D))
    (fits : ∀p s V,G p→KPair_d M p s V→MathiasTree Z w F D U s V→E.MemberSubset (e.map s) g)
    (generic : Generic_d M P L P G) (bg : G b)
    (preserve : ∀p s V,G p→KPair_d M p s V→∀a,Rd_entry_d s a H→
      ∀ O,KPair_d M O S s→∀δ:(hb_model_l Z O).Domain,δ.val=a→
        Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z O))) δ→
        ∃ δ':(hb_model_l ZE T).Domain,δ'.val=e.map a∧Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ') :
    ∃ ω A A₀ Q C : (hb_model_l ZE T).Domain,
      VpHODCollapseSupply Z ZE e T w ω A A₀ Q C∧
      ∀ i δ,Rd_entry_d i δ A→Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ := by
  let W := hb_model_l ZE T
  let ZW := hb_model_zf_l ZE T
  let CW := hb_model_zfc_l ZE T
  let JW := kp_pair_l (ZF.modelsKP ZW)
  let j : FullMap W E := ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have ol := hart.1
  have hwe := real'.1
  have ol' := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp ol
  let lam' : W.Domain := ⟨e.map lam,ha_ordinal_l ZE false T ol'⟩
  have olW := (KP.kp_ord_image_l (ZF.modelsKP ZW) KE j.map j.inj j.full).mpr (show E.IsOrdinal (j.map lam') from ol')
  obtain ⟨ω,hwW⟩ := ZF.exists_omega ZW
  have weq : ω.val=e.map w := (image_omega_kp_l j.map j.inj j.full ZW KE hwW).eq_l ZE.1 hwe
  have wlam : M.mem w lam := (hart.2 w (real.1.isOrdinal K)).mpr
    (by obtain ⟨f,fi,_⟩ := ZF.exists_identityBijection Z J w; exact ⟨f,fi⟩)
  obtain ⟨so,go⟩ := ordered_pair_ob ZE base
  have ro := baire_is_ob ZE (p:=T) real'
  obtain ⟨v,vp⟩ := I.total (e.map S) (e.map R)
  have vo := ob_pair_l ZE T so ro vp
  have uo := ob_trans_l ZE vo (seed_ob ZE vp (vp_seed_image ZE Z e seed))
  have Ho' := vp_ground_od_up Z ZE e ords seed.transitive all uo so Ho
  obtain ⟨B,bf,Bh,br⟩ := vp_clock_branch_sequence Z ZE e real.1 ol space gf hf go Ho'
  let B' : W.Domain := ⟨B,Bh⟩
  have bfW : W.IsSetFunctionFromTo JW B' ω lam' :=
    function_down ZE ZW j (by change E.IsSetFunctionFromTo I B ω.val (e.map lam); rw [weq]; exact bf)
  have witness (a : W.Domain) (al : W.mem a lam') :
      ∃n δ, Rd_entry_d n δ B'∧W.mem a δ∧W.mem δ lam'∧Woodin_d JW δ := by
    obtain ⟨a₀,aol,ae⟩ := (e.full lam a.val).mp al
    obtain ⟨c,cl,above,ac⟩ : ∃c,M.mem c lam∧M.MemberSubset w c∧M.MemberSubset a₀ c := by
      rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) (ol.mem aol) with eq|lt|gt
      · exact ⟨w,wlam,fun _ h=>h,eq ▸ fun _ h=>h⟩
      · exact ⟨a₀,aol,(ol.mem aol).transitive.memberSubset lt,fun _ h=>h⟩
      · exact ⟨w,wlam,fun _ h=>h,(real.1.isOrdinal K).transitive.memberSubset gt⟩
    obtain ⟨V,dense,vread⟩ := vp_local_woodin_dense Z real ad degrees martin space pc order graph hf hr loc
      ol (ol.mem cl) ((hart.2 c (ol.mem cl)).mp cl) above
    obtain ⟨p,pg,pv⟩ := generic.meets b bg V (fun q qq=>dense.2 q qq.1 qq.2.1)
    obtain ⟨s,C,k,O,ps,sk,ck,Op,δ,de,wd⟩ := vread p pv
    have kl := hf.output_mem_of_pairMember sk
    have ak : M.mem a₀ k := by
      rcases KP.ordinal_trichotomy_l K (ol.mem aol) (ol.mem cl) with eq|lt|gt
      · exact eq.symm ▸ ck
      · exact (ol.mem kl).transitive c ck a₀ lt
      · exact (KP.mem_irrefl_d K c (ac c gt)).elim
    obtain ⟨s',C',pair,tree⟩ := (pc p).mp (generic.proper p pg).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pair
    obtain ⟨n,nw,sn⟩ := (space s).mp tree.1
    have nb := br s n k sn nw (fits p s C pg ps tree) sk
    obtain ⟨δ',de',wd'⟩ := preserve p s C pg ps k sk O Op δ de wd
    let n' : W.Domain := ⟨e.map n,ha_ordinal_l ZE false T ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp ((real.1.isOrdinal K).mem nw))⟩
    exact ⟨n',δ',(image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZW)) ZE.1 n' δ' B').mpr
      (show Rd_entry_d (e.map n) δ'.val B from de'.symm ▸ nb),
      show E.mem a.val δ'.val from ae ▸ de'.symm ▸ e.mem.mpr ak,
      show E.mem δ'.val (e.map lam) from de'.symm ▸ e.mem.mpr kl,wd'⟩
  obtain ⟨A,A₀,Q,C,af,prod,values,inc,cof⟩ := vp_actual_cofinal_woodin_product CW hwW olW bfW
    (fun a al=>by obtain ⟨n,δ,nd,ad,_,_⟩ := witness a al; exact ⟨n,δ,nd,ad⟩)
    (fun a al=>by obtain ⟨_,δ,_,ad,dl,wd⟩ := witness a al; exact ⟨δ,dl,ad,wd⟩)
  refine ⟨ω,A,A₀,Q,C,⟨hwW,af,prod,inc,?_,?_⟩,fun i δ id=>(values i δ id).2⟩
  · intro i δ id
    obtain ⟨dl,wd⟩ := values i δ id
    obtain ⟨w₀,X,hw₀,above,reg,strong,_,_⟩ := wd
    obtain rfl := hw₀.eq_l ZW.1 hwW
    obtain ⟨a,al,ae⟩ := (e.full lam δ.val).mp dl
    exact ⟨above,reg,strong,a,ae,(hart.2 a (ol.mem al)).mp al⟩
  · intro a f oa ff fo n nw
    obtain ⟨i,ii,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal K) ff fo
    have al := (hart.2 a oa).mpr ⟨i,ii⟩
    let a' : W.Domain := ⟨e.map a,ha_ordinal_l ZE false T ((KP.kp_ord_image_l K KE e.map e.inj e.full).mp oa)⟩
    exact cof a' (e.mem.mpr al) n nw

#print axioms vp_cofinal_stem_woodin_supply
end UltimateL.HODSeat.RelativeDegree.Vopenka
