import ColumnZhuDeckDecodeDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6500000

structure ZhuDecodedGoodData (w R θ z:M.Domain) where
  base : ZhuOriginalGoodData Z w R θ z
  deck : ZhuDeckDecode Z base.S' w base.kappa base.P base.Q base.C base.F base.T base.NP base.one base.cr base.cd
  localDeck : ∀y U,∀seed:Seed (M:=M) base.S' y U,
    ∃s:Fin 12→(relativeModel Z U).Domain,
      (∀i,(s i).val=([base.S',w,base.kappa,base.P,base.Q,base.C,base.F,base.T,base.NP,
        base.one,base.cr,base.cd]:List M.Domain).get i)∧
      ZhuDeckDecode (la_model_zf_l U Z seed.transitive) (s 0) (s 1) (s 2) (s 3) (s 4)
        (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11)

/-- Repackage one fixed actual original source with the deck's
canonical ordinal-only decoder. No original order or tree changes;
only the maximal carrier is augmented by one actual ordinal packet. -/
theorem zhu_original_decoded_source {w R θ z:M.Domain}(real:Baire_d J w R)(th:Theta J R θ)
    (orig:ZhuOriginalGoodData Z w R θ z):
    Nonempty (ZhuDecodedGoodData Z w R θ z):=by
  obtain ⟨A,c,ao,cr,dec,old,cone,max⟩:=zhu_deck_augment Z real orig.ordS' orig.maxS'
    (th.1.mem orig.small) orig.frame orig.words orig.tree orig.np orig.oneMem
  obtain ⟨b,br,cb,ob⟩:=rel_le_canonical_pair Z (S:=z) real cr orig.coneReal
  have eq y (yr:M.mem y R)(by':RelLe z b y) r (rr:M.mem r R):
      RelLe A r y↔RelLe orig.S r y:=
    (cone y yr (rel_le_trans Z cb by') r rr).trans (orig.sameCone y yr (rel_le_trans Z ob by') r rr)
  have pin y U (yr:M.mem y R)(su:Seed (M:=M) A y U):
      La_d U orig.S∧La_d U w∧La_d U orig.kappa∧La_d U orig.P∧La_d U orig.Q∧La_d U orig.C∧
      La_d U orig.F∧La_d U orig.T∧La_d U orig.NP∧La_d U orig.one∧La_d U orig.cr∧La_d U orig.cd:=by
    obtain ⟨V,sv⟩:=seed_exists Z orig.S' y
    obtain ⟨sh,wh,kh,ph,qh,ch,fh,th,nh,oh,rh,dh⟩:=orig.pins y V yr sv
    have mono {x:M.Domain}(hx:La_d V x):La_d U x:=
      seed_mono_both Z sv (old y U su) (su.contains_right Z) su.transitive hx
    exact ⟨mono sh,mono wh,mono kh,mono ph,mono qh,mono ch,mono fh,mono th,mono nh,mono oh,mono rh,mono dh⟩
  let data:ZhuOriginalGoodData Z w R θ z:=
    { orig with
      S':=A
      cone:=b
      ordS':=ao
      maxS':=max
      coneReal:=br
      sameCone:=eq
      pins:=pin
      coverage:=by
        intro y U yr by' su
        obtain ⟨_,wh,kh,ph,qh,ch,fh,th,nh,oh,_,_⟩:=pin y U yr su
        exact zhu_relative_good_coverage Z real yr ao su orig.source orig.frame orig.words orig.tree
          (eq y yr by') ⟨wh,kh,ph,qh,ch,fh,th,nh,oh⟩ }
  refine ⟨⟨data,dec,?_⟩⟩
  intro y U su
  let N:=relativeModel Z U
  let W:=la_model_zf_l U Z su.transitive
  let j:=la_inner_l Z su.transitive
  let e:FullMap N M:=⟨Subtype.val,j.inj,j.full⟩
  let A₀:N.Domain:=⟨A,su.contains_left Z⟩
  have all:∀a,M.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧e.map a₀=a:=fun a oa=>
    ⟨⟨a,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive oa⟩,
      (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oa,rfl⟩
  obtain ⟨s,eqs,yes⟩:=zhu_deck_decode_down W Z e (A₀:=A₀) all dec
  let t:Fin 12→N.Domain:=Fin.cases A₀ s
  refine ⟨t,Fin.cases rfl eqs,?_⟩
  exact yes

variable {E:Structure.{0}}(ZE:E.Models ZF)(e:FullMap M E)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

include Z ZE in
theorem zhu_actual_original_decoded_source (inner:Im_d e.map)
    {w R θ z f g B A₀ T₀:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R) (seed:Seed (M:=M) A₀ R T₀) (all:∀x,La_d T₀ x)
    (card:M.IsCardinal J θ) (wθ:M.mem w θ)
    (det:∀η,M.mem η θ→OrdinalPullbackDetAt Z w η R)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (upper:Baire_d JE (e.map w) (e.map R)) (ad':AD_d JE)
    (br:M.MemberSubset B R) (bad:¬GhTwoSuslin Z w R B)
    {Λ Y F T:E.Domain} (oΛ:E.IsOrdinal Λ) (pair:E.IsCartesianProduct JE Y (e.map w) Λ)
    (fs:Fseq_space_d JE (e.map w) Y F) (tree:Tree_d F T)
    (read:∀x,E.mem x (e.map R)→(Tp_projection_d JE (e.map w) (e.map w) Y F T x↔E.mem x (e.map B))):
    Nonempty (ZhuDecodedGoodData Z w R θ z):=by
  obtain ⟨d⟩:=zhu_actual_original_good_source Z ZE e inner real ad dc th sub0 seed all card wθ det ze zw idx upper ad' br bad oΛ pair fs tree read
  exact zhu_original_decoded_source Z real th d

#print axioms zhu_actual_original_decoded_source
end UltimateL.RouteCol
