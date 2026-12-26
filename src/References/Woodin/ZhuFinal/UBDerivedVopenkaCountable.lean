import UBVopenkaCanonicalEnum
import ColumnSubsetsCountable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- An actual countable OD basis has countably many OD subsets.
Importantly the canonical ordinal index is countable, not the
possibly very large original OD presentation codes. No CH in an
inner factor is needed for this bound. -/
theorem vp_countable_enum {w R A C E q a f : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (enum : M.IsSetFunctionFromTo J E w A) (onto : M.IsSetSurjectiveOnto J E w A)
    (carrier : VpCarrier Z S A C) (ce : VpCanonicalEnum Z S C q a f) :
    ∃ g,Fn0_d w a g ∧ M.IsSetSurjectiveOnto J g w a := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z A
  obtainₛ B,br' := ⟪D ∈ P | ob_sat_l(S,D)⟫
  have br D : M.mem D B ↔ M.MemberSubset D A ∧ Ob_d S D := (br' D).trans (and_congr (pow D) Iff.rfl)
  obtainₛ (point) h,hf,hr := ⟪i ∈ a ↦ D ∈ B |
    ∃ p,rd_entry0_sat_l(i,p,f) ∧ VpCode(S,A,p,D)⟫ using J
  case value =>
    intro i ia
    obtain ⟨p,pc,ip⟩ := ce.1.2.1.1.1.2.2 i ia
    obtain ⟨D,d⟩ := (carrier p).mp pc
    refine ⟨D,(br D).mpr ⟨d.1, vp_code_od Z d⟩,⟨p,ip,d⟩,?_⟩
    rintro D' ⟨p',ip',d'⟩
    obtain rfl := ce.1.2.1.1.1.1.2 i p p' ip ip'
    exact vp_code_value_unique Z d d'
  have hinj : M.IsSetInjectionFromTo J h a B := ⟨hf,by
    intro i j D id jd
    obtain ⟨_,p,ip,pd⟩ := (hr i D).mp id
    obtain ⟨_,p',jp,p'd⟩ := (hr j D).mp jd
    obtain rfl := vp_code_index_unique Z pd p'd
    exact ce.1.2.1.1.2 i j p ip jp⟩
  have honto : M.IsSetSurjectiveOnto J h a B := by
    intro D db
    obtain ⟨sub,od⟩ := (br D).mp db
    obtain ⟨p,pd⟩ := vp_code_exists Z sub od
    obtain ⟨i,ia,ip⟩ := ce.1.2.1.2 p ((carrier p).mpr ⟨D,pd⟩)
    exact ⟨i,ia,(hr i D).mpr ⟨ia,p,ip,pd⟩⟩
  obtain ⟨z,O,empty,oc⟩ := vp_empty_code Z S A
  have ob : M.mem O B := (br O).mpr ⟨oc.1, vp_code_od Z oc⟩
  obtain ⟨g,gf,go⟩ := ordinal_enumerated_subsets_countable Z real ad dc enum onto ce.1.1 hf honto
    (fun D db=>(br D).mp db |>.1) ⟨O,ob⟩
  obtainₛ (point) k,kf,kr := ⟪n ∈ w ↦ i ∈ a |
    ∃ D,rd_entry0_sat_l(n,D,g) ∧ rd_entry0_sat_l(i,D,h)⟫ using J
  case value =>
    intro n nw
    obtain ⟨D,db,nd⟩ := (fn0_function_l K gf).2.2 n nw
    obtain ⟨i,ia,id⟩ := honto D db
    refine ⟨i,ia,⟨D,nd,id⟩,?_⟩
    rintro j ⟨D',nd',jd⟩
    obtain rfl := (fn0_function_l K gf).1.2 n D D' nd nd'
    exact hinj.2 i j D id jd
  refine ⟨k,fn0_of_function_l K kf,?_⟩
  intro i ia
  obtain ⟨D,db,id⟩ := hf.2.2 i ia
  obtain ⟨n,nw,nd⟩ := go D db
  exact ⟨n,nw,(kr n i).mpr ⟨nw,D,nd,id⟩⟩

#print axioms vp_countable_enum
end UltimateL.HODSeat.RelativeDegree.Vopenka
