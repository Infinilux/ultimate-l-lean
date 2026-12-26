import UBDerivedHCPair
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000

include Z ZE in
/-- All actual HC objects of the Prikry extension, not merely its
literal reals, can be captured by a small forcing over the same HOD.
A single genuine real code is used; the compact decoded object is
recovered internally by the actual Mostowski uniqueness theorem. -/
theorem vp_common_hod_hc (e : FullMap M E) {w R : M.Domain} {T x : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (hc : HCActual (M:=E) (e.map w) x) :
    let W := hb_model_l ZE T
    let ZW := hb_model_zf_l ZE T
    ∃ a,M.IsOrdinal a∧(∃ f,M.IsSetFunctionFromTo I f w a∧M.IsSetSurjectiveOnto I f w a)∧
      ∃ ha : Hb_d T (e.map a),∃ Q L b : W.Domain,∃ G : W.Domain→Prop,
        W.MemberSubset Q ⟨e.map a,ha⟩∧Cond_order_d W Q L Q∧Generic_d W Q L Q G∧
        G b∧(∀ q,W.mem q Q→Entry_d W q b L)∧
        ∃ j : FullMap (extension_l W ZW Q L Q G) E,
          (∃ y,j.map y=x)∧∀ p y,Gval_d W Q L Q G p y→j.map y=p.val := by
  -- Keep the existing public parameter for compatibility.
  have _ := real
  intro W ZW
  obtain ⟨o,oe,ow⟩ := real'.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l ZE real'.1
  obtain ⟨U,h,cover⟩ := hc
  obtain ⟨c,D,F,cf,code⟩ := kc_object_encode_l ZE real'.1 ow idx cover
  obtain ⟨c₀,cr,ce⟩ := (e.full R c).mp ((real'.2 c).mpr (fn0_function_l KE cf.1))
  obtain ⟨a,L,z,H,f₀,oa,ff,fs,ha,hl,hz,Hsub,O,gen,j,⟨y,ey⟩,ground⟩ := capture c₀ cr
  let a' : W.Domain := ⟨e.map a,ha⟩
  let l' : W.Domain := ⟨e.map L,hl⟩
  let z' : W.Domain := ⟨e.map z,hz⟩
  let G := fun p : W.Domain=>E.mem p.val (e.map H)
  let A := extension_l W ZW a' l' z' G
  let ZA := preserves_zf_l O ZW gen
  obtain ⟨v,hv⟩ := ZF.exists_omega ZA
  obtain ⟨p,pe,pv⟩ := hv.1.1
  obtain ⟨f',g',ix'⟩ := kc_index_exists_l ZA hv
  have we := (image_omega_kp_l j.map j.inj j.full ZA KE hv).eq_l ZE.1 real'.1
  have oe' : j.map p=o := ZE.1.eq_of_same_members _ _ (fun a=>⟨fun h=>by
    obtain ⟨u,up,_⟩ := (j.full p a).mp h; exact (pe u up).elim,fun h=>(oe a h).elim⟩)
  have ix := Kc_index_d.image_l ZA ZE j.map j.inj j.full hv ix'
  obtain ⟨fe,ge⟩ := kc_index_unique ZE (we ▸ ix) idx
  have cy : j.map y=c := ey.trans ce
  have yreal : Fn0_d v v y := (rq_fn_image_l ZA ZE j.map j.inj j.full v v y).mpr (we.symm ▸ cy.symm ▸ cf.1)
  have cert := code
  rw [←we,←oe',←fe,←ge,←cy] at cert
  obtain ⟨xA,_,xEq⟩ := hc_pull_code ZA ZE j hv ix' yreal cert
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨Q,S,sub,L₀,G₀,g₀,hb,top,iso⟩ := vp_generic_cone ZW O gen bg
  let B := extension_l W ZW Q S Q G₀
  obtain ⟨k,km,ki,ks,kg⟩ := iso
  have kfull (u : B.Domain) (v : A.Domain) : A.mem v (k u)↔∃ t,B.mem t u∧k t=v := by
    obtain ⟨t,rfl⟩ := ks v
    exact (km t u).symm.trans ⟨fun h=>⟨t,h,rfl⟩,fun ⟨t',h,eq⟩=>ki eq ▸ h⟩
  let j' : FullMap B E := ⟨j.map ∘ k,j.inj.comp ki,by
    intro u v
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := (j.full (k u) v).mp h
      obtain ⟨t,ht,rfl⟩ := (kfull u p).mp hp
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact j.mem.mpr ((km t u).mp ht)⟩
  obtain ⟨xB,xk⟩ := ks xA
  exact ⟨a,oa,⟨f₀,ff,fs⟩,ha,Q,S,b,G₀,sub,L₀,g₀,hb,top,j',⟨xB,(congrArg j.map xk).trans xEq⟩,
    fun p y py=>ground p (k y) ((kg p y).mp py)⟩

#print axioms vp_common_hod_hc
end UltimateL.HODSeat.RelativeDegree.Vopenka
