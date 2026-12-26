import ColumnFixedHCSeed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem ground_reals_enum {W : Structure.{0}} (AC : W.Models ZFC) (e : FullMap W M)
    {w R : M.Domain} {v B : W.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (br : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) v B) :
    ∃ g,M.IsSetFunctionFromTo J g w (e.map B) ∧ M.IsSetSurjectiveOnto J g w (e.map B) := by
  let T := ZFC.models_zf_l AC
  let I := kp_pair_l (ZF.modelsKP T)
  have vw := (image_omega_kp_l e.map e.inj e.full T K br.1).eq_l Z.1 real.1
  have sub : M.MemberSubset (e.map B) R := by
    intro x xb
    obtain ⟨y,yB,rfl⟩ := (e.full B x).mp xb
    exact (real.2 (e.map y)).mpr (vw ▸ image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 y).mp yB))
  obtain ⟨α,f,oa,ff,fo⟩ := ZFC.ordinal_enum_l AC I B
  have oa' := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP T) K).mp oa
  have fi := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff
  have onto : M.IsSetSurjectiveOnto J (e.map f) (e.map α) (e.map B) := by
    intro x xb
    obtain ⟨y,yb,rfl⟩ := (e.full B x).mp xb
    obtain ⟨a,aa,ay⟩ := fo y yb
    exact ⟨e.map a,e.mem.mpr aa,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 ..).mp ay⟩
  obtain ⟨a,ab⟩ := baire_nonempty_l I T br
  obtain ⟨g,gf,go⟩ := ordinal_enumerated_real_set_countable Z real ad dc sub oa' fi onto (e.mem.mpr ab)
  exact ⟨g,fn0_function_l K gf,go⟩

include Z in
theorem local_missing_real_counted_subsets {w R S T x z U V : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a)
    (xr : M.mem x R) (zr : M.mem z R)
    (sseed : Seed (M:=M) S x U) (tseed : Seed (M:=M) T x V)
    (zt : La_d V z) (zn : ¬ La_d U z) :
    ∃ y U' V' A E,M.mem y R ∧ (∀ B D,Seed (M:=M) B y D → La_d D x) ∧
      Seed (M:=M) S y U' ∧ Seed (M:=M) T y V' ∧
      La_d V' A ∧ La_d V' E ∧
      M.IsSetFunctionFromTo J E w A ∧ M.IsSetSurjectiveOnto J E w A ∧
      ∀ a,La_d U' a → M.MemberSubset a w → M.mem a A := by
  let W := relativeModel Z U
  let CW := ordinal_real_relative_zfc Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) sseed
  let TW := ZFC.models_zf_l CW
  let I := kp_pair_l (ZF.modelsKP TW)
  let im := la_inner_l Z sseed.transitive
  let e : FullMap W M := ⟨Subtype.val,im.1,im.full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) sseed.transitive (real.1.isOrdinal K)⟩
  let s0 : W.Domain := ⟨S,sseed.contains_left Z⟩
  let x0 : W.Domain := ⟨x,sseed.contains_right Z⟩
  have ww : W.IsOmega w0 := la_omega_l U Z sseed.transitive real.1
  obtain ⟨B,br⟩ := baire_exists_l I TW ww
  obtain ⟨enum,ef,eo⟩ := ground_reals_enum Z CW e real ad dc br
  obtain ⟨one,oe,ow⟩ := real.1.1.1
  obtain ⟨b,bits⟩ := make_enum_bits Z (g:=enum) (one:=one) real
  obtain ⟨F,X,Pi,Uf,Hb,fs,xspec,xc,ult,split,_,splitall⟩ :=
    external_real_splits_ground_tests Z CW e br real zr (fun a _ eq=>zn (eq ▸ a.property))
  obtain ⟨jX,jXi⟩ := xc
  have xci : M.CardinalLessOrEqual J (e.map X) w := ⟨e.map jX,
    image_injection_l (hEM:=TW.1) (hPM:=KP.exists_pair (ZF.modelsKP TW)) (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full jXi⟩
  obtain ⟨F',P,L,H,h,space,O,pc,order,hH,gen,hf,fit,read⟩ :=
    mathias_branch_for_code Z CW e (b:=b) (one:=one) ww real ad dc xci ult splitall
  obtain ⟨hc,Fhc,Xhc⟩ := prefix_mathias_hc CW ww fs xspec ⟨jX,jXi⟩ space pc
  have ccc := mathias_ccc TW ult (ZF.countable_fseq_l I TW ww ⟨jX,jXi⟩ space) pc order
  let BQ := extension_l W TW P L P (fun p=>M.mem (e.map p) H)
  obtain ⟨CE,anchor,k,j,h0,bg,align,law,ords,hfun,he⟩ :=
    mathias_branch_in_extension CW Z e ww space ult pc order O hH gen hf read
  let TE := ZFC.models_zf_l CE
  let KE := ZF.modelsKP TE
  let JE := kp_pair_l KE
  have omegaE := image_omega_kp_l k.map k.inj k.full TW KE ww
  have xreal : Fn0_d w0 w0 x0 := (rq_fn_image_l TW Z e.map e.inj e.full w0 w0 x0).mpr (fn0_of_function_l K ((real.2 x).mp xr))
  have xhc := hc_actual_image TW TE k (actual_real_hc_zf TW ww xreal)
  have hhc : HCActual (M:=BQ) (k.map w0) h0 := by
    exact hc_actual_function CE omegaE (ZF.exists_inclusionInjection TE JE (fun _ h=>h))
      hfun (fun i iw=>hc_nat CE omegaE iw) (fun i a ia=>by
        obtain ⟨v,vX,rfl⟩ := (k.full X a).mp (hfun.output_mem_of_pairMember ia)
        exact hc_member (hc_actual_image TW TE k Xhc) (k.mem.mpr vX))
  obtain ⟨pair,pp⟩ := JE.total (k.map x0) h0
  obtain ⟨C,jc,cover⟩ := hc_actual_pair CE omegaE xhc hhc pp
  obtain ⟨o,oe',ow'⟩ := omegaE.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l TE omegaE
  obtain ⟨y0,D,Fb,yb,ycode⟩ := kc_object_encode_l TE omegaE ow' idx cover
  let y := j.map y0
  have yfn : Fn0_d w w y := by
    have move := (rq_fn_image_l TE Z j.map j.inj j.full (k.map w0) (k.map w0) y0).mp yb.1
    simpa only [align w0] using move
  have yr := (real.2 y).mpr (fn0_function_l K yfn)
  have unpack B D (ds : Seed (M:=M) B y D) : La_d D x ∧ La_d D h := by
    let Q := relativeModel Z D
    let VQ := la_model_zf_l D Z ds.transitive
    let qi := la_inner_l Z ds.transitive
    let q : FullMap Q M := ⟨Subtype.val,qi.1,qi.full⟩
    let v : Q.Domain := ⟨w,la_ordinal_l D (ZF.models_kpi_l Z) ds.transitive (real.1.isOrdinal K)⟩
    let c : Q.Domain := ⟨y,ds.contains_right Z⟩
    have vω : Q.IsOmega v := la_omega_l D Z ds.transitive real.1
    obtain ⟨p,pe,pw⟩ := vω.1.1
    obtain ⟨a,ae⟩ := fixed_hc_code_capture TE VQ Z j q omegaE vω oe' pe idx yb.1 ycode (c:=c) rfl
    have pair' := (show KPair_d M (j.map pair) (j.map (k.map x0)) (j.map h0) from image_kpair_l j.map j.full pp)
    have pair'' : KPair_d M (q.map a) x h := by
      rw [ae,←he]
      change KPair_d M (j.map pair) (e.map x0) (j.map h0)
      rw [←align x0]; exact pair'
    obtain ⟨a',b',p',ax,bh⟩ := image_kpair_pull_l (ZF.modelsKP VQ) Z.1 q.map q.inj q.full pair''
    exact ⟨ax ▸ a'.property,bh ▸ b'.property⟩
  obtain ⟨U',su⟩ := seed_exists Z S y
  obtain ⟨V',tv⟩ := seed_exists Z T y
  obtain ⟨xx,hh⟩ := unpack T V' tv
  have zz : La_d V' z := seed_mono_both Z tseed (tv.contains_left Z) xx tv.transitive zt
  let Q := relativeModel Z V'
  let VQ := la_model_zf_l V' Z tv.transitive
  let IQ := kp_pair_l (ZF.modelsKP VQ)
  let qi := la_inner_l Z tv.transitive
  let q : FullMap Q M := ⟨Subtype.val,qi.1,qi.full⟩
  let v : Q.Domain := ⟨w,la_ordinal_l V' (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
  let z' : Q.Domain := ⟨z,zz⟩
  let h' : Q.Domain := ⟨h,hh⟩
  have vω : Q.IsOmega v := la_omega_l V' Z tv.transitive real.1
  obtain ⟨B',br'⟩ := baire_exists_l IQ VQ vω
  -- The external enumeration initially has range exactly e(B), not all outer reals.
  have ef' : M.IsSetFunctionFromTo J enum w R := ⟨ef.1,ef.2.1,fun i iw=>by
    obtain ⟨r,rb,ir⟩ := ef.2.2 i iw
    obtain ⟨r0,rB,rfl⟩ := (e.full B r).mp rb
    exact ⟨e.map r0,(real.2 _).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 r0).mp rB)),ir⟩⟩
  obtain ⟨enum',enf,ene⟩ := recover_enum_from_branch Z VQ q (z:=z') (h:=h') (S:=e.map X) br' real ef' hf
    (fun a aX=>⟨fun h=>((split a).mp h).2,fun h=>(split a).mpr ⟨aX,h⟩⟩) fit bits
  have coverage r (rf : Fn0_d w0 w0 r) : ∃ i c,Rd_entry_d i c enum' ∧ q.map c=e.map r := by
    obtain ⟨n,nw,nr⟩ := eo (e.map r) (e.mem.mpr ((br.2 r).mpr (fn0_function_l (ZF.modelsKP TW) rf)))
    obtain ⟨i,iw,rfl⟩ := (q.full v n).mp nw
    have nr' : Rd_entry_d (q.map i) (e.map r) (q.map enum') := ene.symm ▸ nr
    obtain ⟨i',c,ic,ii,ce⟩ := image_entry_pull_l (ZF.modelsKP VQ) Z.1 q.map q.inj q.full nr'
    exact ⟨i',c,ic,ce⟩
  obtain ⟨A,E,af,ao,count⟩ := mathias_extension_subsets_counted CW VQ Z e q (h':=h') ww br' pc Fhc hc ccc O hH gen bg j law enf coverage read
  have allord a (oa : M.IsOrdinal a) : ∃ i,j.map i=a := by
    let t : W.Domain := ⟨a,la_ordinal_l U (ZF.models_kpi_l Z) sseed.transitive oa⟩
    exact ⟨k.map t,align t⟩
  have images := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) q.map q.inj q.full af
  have onto : M.IsSetSurjectiveOnto J (q.map E) w (q.map A) := by
    intro a aa
    obtain ⟨a',aA,rfl⟩ := (q.full A a).mp aa
    obtain ⟨i,iw,ia⟩ := ao a' aA
    exact ⟨q.map i,q.mem.mpr iw,(image_entry_iff_l q.map q.inj q.full (KP.exists_pair (ZF.modelsKP VQ)) Z.1 ..).mp ia⟩
  refine ⟨y,U',V',A.val,E.val,yr,fun B D ds=>(unpack B D ds).1,su,tv,A.property,E.property,images,onto,?_⟩
  intro a aU aW
  obtain ⟨a0,ae⟩ := seed_full_contains TE Z j allord (align s0) (show j.map y0=y from rfl) su aU
  exact ae ▸ count a0 (ae.symm ▸ aW)

#print axioms local_missing_real_counted_subsets
end UltimateL.RouteCol
