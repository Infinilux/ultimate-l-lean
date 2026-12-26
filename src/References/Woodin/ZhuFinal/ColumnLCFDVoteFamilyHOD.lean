import ColumnLCFDVoteFamilyOD
import ColumnCollapseCanonicalOD
import YesMetaZFC.Model.Forcing.Ground.CheckPool
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3000000

noncomputable def lcVoteHODMap {p q:M.Domain} (po:Ob_d q p):FullMap (hb_model_l Z p) (hb_model_l Z q):=
  ⟨fun a=>⟨a.val,vp_hb_mono Z po a.val a.property⟩,
   fun _a _b h=>Subtype.ext (congrArg (fun z:(hb_model_l Z q).Domain=>z.val) h),
   fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
     fun ⟨_b,h,eq⟩=>eq ▸ h⟩⟩

/-- The family is hereditary OD in the smaller parameter model. In
particular every voted-on subset is an old subset, not a new subset
of the tuple space of the larger HOD. -/
theorem vote_family_hod_recover {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    {D v B Ar J Q H c len T z o κ F:(hb_model_l Z q).Domain}
    (A P:(hb_model_l Z p).Domain)
    (fam:LCVoteFamily (hb_model_zfc_l Z q) D v B Ar J Q H c len T z o κ
      ((lcVoteHODMap Z po).map A) ((lcVoteHODMap Z po).map P) F)
    (ff:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F)
    (fd:(hb_model_l Z q).IsDomainOf (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) ((lcVoteHODMap Z po).map A) F)
    (fo:Ob_d p F.val):
    ∃F0:(hb_model_l Z p).Domain,
      (lcVoteHODMap Z po).map F0=F∧
      (hb_model_l Z p).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) F0∧
      (hb_model_l Z p).IsDomainOf (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) A F0:=by
  let N:=hb_model_l Z p
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let V:=hb_model_zf_l Z p
  let j:=lcVoteHODMap Z po
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨_b,h,eq⟩=>eq ▸ h⟩⟩
  have rowh (a U:L.Domain) (au:Rd_entry_d a U F):Hb_d p a.val∧Hb_d p U.val:=by
    obtain ⟨as,n,nw,af,ur⟩:=(fam.2 a U).mp au
    obtain ⟨a0,_,ae⟩:=(j.full A a).mp as
    have ah:Hb_d p a.val:=(congrArg Subtype.val ae) ▸ a0.property
    let ψ:UnarySchema 2:=⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
    let η:Env L 2:=⟨fun i=>[a,F].get i,fun _=>a⟩
    have uo:Ob_d p U.val:=by
      apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η
        (Fin.cases (oa_bracket_l.mp (ha_oa_l ah)) (Fin.cases fo (fun i=>i.elim0))) U
      intro U'
      have sat:ψ.denote η U'↔Rd_entry_d a U' F:=by
        simp only [ψ,η,schema_eval,rd_entry0_sat_l W.1];rfl
      exact sat.trans ⟨fun h=>ff.2 a U' U h au,fun eq=>eq.symm ▸ au⟩
    refine ⟨ah,ha_of_members_l Z (oa_bracket_l.mpr uo) ?_⟩
    intro b bu
    obtain ⟨b',bu',be⟩:=(e.full U b).mp bu
    obtain ⟨b0,_,eq⟩:=(j.full P b').mp ((ur b').mp bu').1
    exact (show b0.val=b from (congrArg Subtype.val eq).trans be) ▸ b0.property
  have fh:Hb_d p F.val:=by
    apply ha_of_members_l Z (oa_bracket_l.mpr fo)
    intro r rf
    obtain ⟨r',hr,eq⟩:=(e.full F r).mp rf
    obtain ⟨a,U,pair'⟩:=ff.1 r' hr
    obtain ⟨ah,uh⟩:=rowh a U ⟨r',pair',hr⟩
    exact eq ▸ vp_hb_kpair Z ah uh (image_kpair_l e.map e.full pair')
  let F0:N.Domain:=⟨F.val,fh⟩
  have eq:j.map F0=F:=Subtype.ext rfl
  have read a U:N.PairMember (kp_pair_l (ZF.modelsKP V)) a U F0↔Rd_entry_d (j.map a) (j.map U) F:=
    eq ▸ (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..)
  refine ⟨F0,eq,⟨?_,?_⟩,?_⟩
  · intro r rf
    obtain ⟨a,U,pr⟩:=ff.1 (j.map r) (eq ▸ j.mem.mpr rf)
    obtain ⟨a0,U0,pr0,_,_⟩:=image_kpair_pull_l (ZF.modelsKP V) W.1 j.map j.inj j.full pr
    exact ⟨a0,U0,pr0⟩
  · intro a U U' au au'
    exact j.inj (ff.2 (j.map a) (j.map U) (j.map U') ((read ..).mp au) ((read ..).mp au'))
  · intro a
    constructor
    · intro aA
      obtain ⟨U,au⟩:=(fd (j.map a)).mp (j.mem.mpr aA)
      obtain ⟨a0,U0,au0,ae,_ue⟩:=image_entry_pull_l (ZF.modelsKP V) W.1 j.map j.inj j.full (eq.symm ▸ au)
      exact ⟨U0,(j.inj ae) ▸ au0⟩
    · rintro ⟨U,au⟩
      exact j.mem.mp ((fd (j.map a)).mpr ⟨j.map U,(read ..).mp au⟩)

#print axioms vote_family_hod_recover
end UltimateL.RouteCol.LCFD
