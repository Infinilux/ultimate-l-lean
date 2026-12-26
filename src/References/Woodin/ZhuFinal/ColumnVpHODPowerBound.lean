import ColumnVpHODWeakCoding
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpNormDecode / vpNormDecode_m (w R θ F U a c A) in M using Z,Z.1,I :=
  ⟪∀i∈θ,i∈A↔∃r∈R,rd_entry0_sat_l(c,r,U)∧∃y∈R,GhSplit(w,r,y,a)∧rd_entry0_sat_l(y,i,F)⟫
theorem vp_norm_decode_unique {w R θ F U a c A B : M.Domain}
    (as' : M.MemberSubset A θ) (bs : M.MemberSubset B θ)
    (ca : VpNormDecode Z w R θ F U a c A) (cb : VpNormDecode Z w R θ F U a c B) :
    A=B := by
  apply Z.1.eq_of_same_members
  intro i
  exact ⟨fun ia=>(cb i (as' i ia)).mpr ((ca i (as' i ia)).mp ia),fun ib=>(ca i (bs i ib)).mpr ((cb i (bs i ib)).mp ib)⟩

theorem vp_norm_cover_surjection {w R θ F U a Q A0 : M.Domain}
    (a0 : M.mem A0 Q) (sub : ∀A,M.mem A Q→M.MemberSubset A θ)
    (codes : ∀A,M.mem A Q→∃c,M.mem c R∧VpNormDecode Z w R θ F U a c A) :
    ∃G,M.IsSetFunctionFromTo I G R Q∧M.IsSetSurjectiveOnto I G R Q := by
  obtainₛ (point) G,gf,gr := ⟪c∈R ↦ A∈Q | (A∈Q∧VpNormDecode(w,R,θ,F,U,a,c,A))∨
    ((∀B∈Q,¬VpNormDecode(w,R,θ,F,U,a,c,B))∧A=A0)⟫ using I
  case value =>
    intro c cr
    by_cases yes : ∃A,M.mem A Q∧VpNormDecode Z w R θ F U a c A
    · obtain ⟨A,aq,code⟩ := yes
      refine ⟨A,aq,.inl ⟨aq,code⟩,?_⟩
      rintro B (⟨bq,code'⟩|⟨no,_⟩)
      · exact vp_norm_decode_unique Z (sub A aq) (sub B bq) code code'
      · exact (no A aq code).elim
    · have none : ∀A,M.mem A Q→¬VpNormDecode Z w R θ F U a c A := fun A aq code=>yes ⟨A,aq,code⟩
      refine ⟨A0,a0,.inr ⟨none,rfl⟩,?_⟩
      rintro B (⟨bq,code⟩|⟨_,eq⟩)
      · exact (none B bq code).elim
      · exact eq.symm
  refine ⟨G,gf,?_⟩
  intro A aq
  obtain ⟨c,cr,code⟩ := codes A aq
  exact ⟨c,cr,(gr c A).mpr ⟨cr,.inl ⟨aq,code⟩⟩⟩

include Z in
/-- Hereditary OD inclusion when the parameter itself is definable.
No representative selection is used in the inclusion. -/
theorem vp_hb_mono {p q : M.Domain} (po : Ob_d q p) : ∀a,Hb_d p a→Hb_d q a := by
  intro a
  rintro ⟨T,tr,at',all⟩
  exact ⟨T,tr,at',fun x xt=>oa_bracket_l.mpr (ob_trans_l Z po (oa_bracket_l.mp (all x xt)))⟩

theorem vp_hod_power_bound {S w R x d q p T : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d) (po : Ob_d q p)
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (space : Fseq_space_d I w w T)
    (v B T' θ : (hb_model_l Z q).Domain)
    (vw : v.val=w) (dd : B.val=d) (tt : T'.val=T)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (th : (hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B)
    (norm : ∀α,M.mem α θ.val→(∃o,M.mem o α)→∃F,M.IsSetFunctionFromTo I F d α∧M.IsSetSurjectiveOnto I F d α∧Ob_d p F) :
    let N := hb_model_l Z p
    let V := hb_model_zf_l Z p
    ∀α P : N.Domain,N.IsOrdinal α→M.mem α.val θ.val→(∃o,N.mem o α)→N.IsPowerSetOf P α→
      ∃β : N.Domain,N.IsOrdinal β∧M.mem β.val θ.val∧N.Equinumerous (kp_pair_l (ZF.modelsKP V)) β P := by
  intro N V α P oα aθ ne pow
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let C := hb_model_zfc_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let j : FullMap N H := ⟨fun a=>⟨a.val,vp_hb_mono Z po a.val a.property⟩,
    fun a b h=>Subtype.ext (congrArg (fun z : H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨z,h,eq⟩=>eq ▸ h⟩⟩
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let α' := j.map α
  let Q := j.map P
  have aord : H.IsOrdinal α' := (image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP V) (ZF.modelsKP W)).mp oα
  have aordM := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp aord
  obtain ⟨F,ff,fo,Fod⟩ := norm α.val aθ (by obtain ⟨o,oa⟩ := ne; exact ⟨o.val,oa⟩)
  have Fh := vp_od_graph_hb Z (dd ▸ B.property) aordM ff (ob_trans_l Z po Fod)
  let F' : H.Domain := ⟨F,Fh⟩
  have ff' := function_down Z W e (show M.IsSetFunctionFromTo I (e.map F') (e.map B) (e.map α') from by
    rw [show e.map B=d from dd]; exact ff)
  have fo' : H.IsSetSurjectiveOnto J F' B α' := by
    intro y ya
    obtain ⟨r,rd,ry⟩ := fo y.val (e.mem.mpr ya)
    obtain ⟨r',rB,rfl⟩ := (e.full B r).mp (show M.mem r (e.map B) from by rw [show e.map B=d from dd]; exact rd)
    exact ⟨r',rB,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mpr ry⟩
  obtain ⟨U,a,covers⟩ := vp_hod_weak_coding_od Z real ord xr deg pair so do' no space v B T' α' F'
    vw dd tt br finite (ob_ordinal_l Z p aordM) Fod aord ff' fo'
  obtain ⟨empty,emp⟩ := KP.exists_empty (ZF.modelsKP V)
  have A0 : H.mem (j.map empty) Q := j.mem.mpr ((pow empty).mpr (fun y ye=>(emp y ye).elim))
  have sub A (AQ : H.mem A Q) : H.MemberSubset A α' := by
    obtain ⟨A',A'P,rfl⟩ := (j.full P A).mp AQ
    exact (image_subset_iff_l j.map j.inj j.full).mpr ((pow A').mp A'P)
  have codes A (AQ : H.mem A Q) : ∃c,H.mem c B∧VpNormDecode W v B α' F' U a c A := by
    obtain ⟨A',A'P,rfl⟩ := (j.full P A).mp AQ
    exact covers (j.map A') (sub _ (j.mem.mpr A'P)) (oa_bracket_l.mp (ha_oa_l A'.property))
  obtain ⟨G,gf,gs⟩ := vp_norm_cover_surjection W A0 sub codes
  obtain ⟨β,card,i,bj⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP V)) (hb_model_zfc_l Z p) P
  have oβ : H.IsOrdinal (j.map β) := (image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP V) (ZF.modelsKP W)).mp card.1
  have bi : H.IsSetInjectionFromTo J (j.map i) (j.map β) Q :=
    image_injection_l (hEM:=V.1) (hPM:=KP.exists_pair (ZF.modelsKP V)) (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
      j.map j.inj j.full bj.1
  obtain ⟨k,ki⟩ := ZFC.surjection_bound_l J C gf gs
  have inj : H.CardinalLessOrEqual J (j.map β) B := ZF.exists_compositionInjection W J bi ki
  have lt := (th.2 (j.map β) oβ).mpr inj
  exact ⟨β,card.1,e.mem.mpr lt,⟨i,bj⟩⟩

#print axioms vp_hod_power_bound
end UltimateL.RouteCol

