import ColumnVpHODInaccessible
import ColumnLCFDActualStrongSource
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The true local Θ is inaccessible in the ambient-parameter HOD,
not merely in the relative constructible model. All powerset bounds
come from the actual OD-only coding game proved above. -/
theorem source_hod_inaccessible_column {S w R x d q p T : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (cap : ∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so : Ob_d p S) (do' : Ob_d p d) (po : Ob_d q p)
    (no : ¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p)
    (space : Fseq_space_d I w w T)
    (src:LocalStrongSource Z q p S w d T) :
    let N := hb_model_l Z p
    let V := hb_model_zf_l Z p
    ∃v θ : N.Domain,v.val=w∧θ.val=src.θ.val∧N.IsOmega v∧N.mem v θ∧
      N.IsRegularCardinal (kp_pair_l (ZF.modelsKP V)) θ∧N.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP V)) θ∧
      (∃f,M.IsSetFunctionFromTo I f w θ.val∧M.IsSetSurjectiveOnto I f w θ.val)∧
      (∀α,M.mem α θ.val→(∃o,M.mem o α)→∃F,M.IsSetFunctionFromTo I F d α∧M.IsSetSurjectiveOnto I F d α∧Ob_d p F) := by
  intro N V
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let C := hb_model_zfc_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let I₀ := kp_pair_l (ZF.modelsKP V)
  let j : FullMap N H := ⟨fun a=>⟨a.val,vp_hb_mono Z po a.val a.property⟩,
    fun a b h=>Subtype.ext (congrArg (fun z : H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,B,θ,vw,dd,br,Th,th,reg,counted,norm,miss⟩ := vp_hod_od_theta Z real ad dc ord xr deg pair cap so do' po
  have θordM := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp th.1
  let θ0 : N.Domain := ⟨θ.val,ha_ordinal_l Z false p θordM⟩
  have θeq : j.map θ0=θ := Subtype.ext rfl
  have reg0 := vp_regular_full_reflect V W j (θeq.symm ▸ reg)
  obtain ⟨v0,v0ω⟩ := ZF.exists_omega V
  have veq : j.map v0=v := (br.1.eq_l W.1 (image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP W) v0ω)).symm
  have inθ : H.mem v θ := (th.2 v (br.1.isOrdinal (ZF.modelsKP W))).mpr (vp_constant_real_injection C br)
  have inθ0 : N.mem v0 θ0 := j.mem.mp (veq.symm ▸ θeq.symm ▸ inθ)
  have v0w : v0.val=w := (congrArg Subtype.val veq).trans vw
  obtain ⟨T',finite⟩ := ZF.fseq_space_exists_l J W br.1 v
  have T'eq : T'.val=T := Z.1.eq_of_same_members _ _ fun t=>
    ((finite_natural_space_image Z W e br.1 finite t).trans (vw.symm ▸ space t).symm)
  have powerBound := vp_hod_power_bound Z real ord xr deg pair so do' po no space v B T' θ vw dd T'eq br finite th norm
  have allBound (α P : N.Domain) (aθ : N.mem α θ0) (pow : N.IsPowerSetOf P α) :
      ∃β,N.mem β θ0∧N.Equinumerous I₀ β P := by
    by_cases ne : ∃o,N.mem o α
    · obtain ⟨β,oβ,bθ,bj⟩ := powerBound α P (reg0.isCardinal.1.mem aθ) aθ ne pow
      exact ⟨β,bθ,bj⟩
    · have emp : ∀o,¬N.mem o α := fun o oa=>ne ⟨o,oa⟩
      obtain ⟨o,oe,ow⟩ := v0ω.1.1
      have eq : α=o := V.1.eq_of_same_members _ _ fun z=>⟨fun h=>(emp z h).elim,fun h=>(oe z h).elim⟩
      obtain ⟨one,succ,onew⟩ := v0ω.1.2 o ow
      have same : P=one := V.1.eq_of_same_members _ _ fun y=>by
        constructor
        · intro yp
          have yeq : y=o := V.1.eq_of_same_members _ _ fun z=>⟨fun h=>(emp z ((pow y).mp yp z h)).elim,fun h=>(oe z h).elim⟩
          exact (succ y).mpr (.inr (fun _=>yeq ▸ Iff.rfl))
        · intro y1
          rcases (succ y).mp y1 with yo|eqy
          · exact (oe y yo).elim
          · exact (pow y).mpr (fun z zy=>(oe z ((eqy z).mp zy)).elim)
      exact ⟨one,reg0.isCardinal.1.transitive v0 inθ0 one onew,same.symm ▸ Structure.Equinumerous.refl V I₀ one⟩
  have strong : N.IsStrongLimitCardinal I₀ θ0 := by
    refine ⟨reg0.isCardinal,?_⟩
    intro α aθ P pow
    obtain ⟨β,bθ,bj⟩ := allBound α P aθ pow
    have ge := bj.symm V I₀
    obtain ⟨f,fi⟩ := ge
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection V I₀ (reg0.isCardinal.1.transitive.memberSubset bθ)
    refine ⟨ZF.exists_compositionInjection V I₀ fi.1 gi,?_⟩
    intro eq
    exact reg0.isCardinal.2 β bθ (bj.trans V I₀ eq)
  have bEq:B=src.B:=Subtype.ext (dd.trans src.dd.symm)
  have sh:H.IsHartogsNumber J src.θ B:=bEq.symm ▸ src.hart
  have θsame:θ=src.θ:=W.1.eq_of_same_members _ _ fun y=>⟨fun yt=>
    (sh.2 y (th.1.mem yt)).mpr ((th.2 y (th.1.mem yt)).mp yt),fun yt=>
    (th.2 y (sh.1.mem yt)).mpr ((sh.2 y (sh.1.mem yt)).mp yt)⟩
  exact ⟨v0,θ0,v0w,congrArg Subtype.val θsame,v0ω,inθ0,reg0,strong,counted,norm⟩
#print axioms source_hod_inaccessible_column
end UltimateL.RouteCol.LCFD

