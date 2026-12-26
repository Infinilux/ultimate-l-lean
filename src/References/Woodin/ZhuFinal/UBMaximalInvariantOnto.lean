import UBMaximalGenericRank
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000
/-- Every actual section on degrees lifts to an invariant function
of real representatives, without choosing a representative. -/
theorem vp_factor_lift {R S D h γ : M.Domain}
    (space : RelDegreeSpace R S D)
    (hf : M.IsSetFunctionFromTo J h D γ) :
    ∃ f,M.IsSetFunctionFromTo J f R γ ∧ VpInvariant (M:=M) S f ∧
      VpDegreeFactor (M:=M) R S D f h := by
  obtainₛ (point) f,ff,fr := ⟪x ∈ R ↦ i ∈ γ | ∃ d ∈ D,RelDegree(R,S,x,d) ∧ rd_entry0_sat_l(d,i,h)⟫ using J
  case value =>
    intro x xr
    obtain ⟨d,xd⟩ := relative_degree Z R S x
    have dd := (space d).mpr ⟨x,xr,xd⟩
    obtain ⟨i,ig,di⟩ := hf.2.2 d dd
    refine ⟨i,ig,⟨d,dd,xd,di⟩,?_⟩
    rintro j ⟨p,pd,xp,pj⟩
    have eq := (relative_degree_eq Z xr xr xp xd).mpr ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
    exact hf.1.2 d i j di (eq ▸ pj)
  refine ⟨f,ff,?_,?_⟩
  · intro x y i j xi yj eq
    obtain ⟨xr,d,dd,xd,di⟩ := (fr x i).mp xi
    obtain ⟨yr,q,qd,yq,qj⟩ := (fr y j).mp yj
    have ed := (relative_degree_eq Z xr yr xd yq).mpr eq
    exact hf.1.2 d i j di (ed.symm ▸ qj) ▸ fun _=>Iff.rfl
  · intro x xr d dd xd i
    constructor
    · intro xi
      obtain ⟨_,p,pd,xp,pi⟩ := (fr x i).mp xi
      have eq := (relative_degree_eq Z xr xr xp xd).mpr ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
      exact eq ▸ pi
    · intro di
      exact (fr x i).mpr ⟨xr,d,dd,xd,di⟩

theorem vp_invariant_rank_onto {w R S P γ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : M.IsFunctionSpace J P R γ)
    (ord : M.IsOrdinal γ) (ne : ∃ o,M.mem o γ) :
    ∃ I δ Q, M.IsOrdinal δ ∧
      (∀ f,M.mem f I ↔ M.mem f P ∧ VpInvariant (M:=M) S f) ∧
      M.IsSetFunctionFromTo J Q I δ ∧ M.IsSetSurjectiveOnto J Q I δ ∧
      ∀ f g a b,Rd_entry_d f a Q → Rd_entry_d g b Q →
        (a=b ↔ VpInvEq (M:=M) R S f g) ∧
        (M.mem a b ↔ VpInvLt (M:=M) R S f g) := by
  obtain ⟨D,ds⟩ := relative_degree_space Z R S
  obtain ⟨U,ul⟩ := relative_martin_exists Z R S D
  obtain ⟨G,δ,k,rank⟩ := rq_ordinal_quotient_l Z real.1 dc ord ne
    (relative_martin_maximal Z real ad ds ul) (relative_martin_complete Z real dc ds ul)
  obtainₛ I,ir := ⟪f ∈ P | VpInvariant(S,f)⟫
  obtainₛ (point) Q,qf,read := ⟪f ∈ I ↦ a ∈ δ | ∃ h ∈ G,VpDegreeFactor(R,S,D,f,h) ∧ rd_entry0_sat_l(h,a,k)⟫ using J
  case value =>
    intro f fi
    have fi' := (ir f).mp fi
    obtain ⟨h,hf,fac⟩ := vp_invariant_factor Z ds ((space f).mp fi'.1) fi'.2
    obtain ⟨a,aδ,ha⟩ := rank.function.2.2 h ((rank.space h).mpr hf)
    refine ⟨a,aδ,⟨h,(rank.space h).mpr hf,fac,ha⟩,?_⟩
    rintro b ⟨k',kg,kfac,kb⟩
    have kf := (rank.space k').mp kg
    have hEq : h=k' := by
      apply hf.1.1.eq_of_pairMember_iff Z.1 kf.1.1
      intro d i
      constructor
      · intro hi
        have dd := hf.input_mem_of_pairMember hi
        obtain ⟨x,xr,xd⟩ := (ds d).mp dd
        exact (kfac x xr d dd xd i).mp ((fac x xr d dd xd i).mpr hi)
      · intro ki
        have dd := kf.input_mem_of_pairMember ki
        obtain ⟨x,xr,xd⟩ := (ds d).mp dd
        exact (fac x xr d dd xd i).mp ((kfac x xr d dd xd i).mpr ki)
    exact rank.function.1.2 h a b ha (hEq.symm ▸ kb)
  refine ⟨I,δ,Q,rank.ordinal,ir,qf,?_,?_⟩
  · intro a aδ
    obtain ⟨h,hg,ha⟩ := rank.onto a aδ
    obtain ⟨f,ff,fi,fac⟩ := vp_factor_lift Z ds ((rank.space h).mp hg)
    have fI := (ir f).mpr ⟨(space f).mpr ff,fi⟩
    exact ⟨f,fI,(read f a).mpr ⟨fI,h,hg,fac,ha⟩⟩
  · intro f g a b fa gb
    obtain ⟨_,h,hg,hfac,ha⟩ := (read f a).mp fa
    obtain ⟨_,k',kg,kfac,kb⟩ := (read g b).mp gb
    obtain ⟨eq,lt⟩ := vp_factor_compare Z ds ul hfac kfac ((rank.space h).mp hg) ((rank.space k').mp kg)
    exact ⟨(rank.read h k' a b ha kb).1.trans eq,(rank.read h k' a b ha kb).2.trans lt⟩

#print axioms vp_invariant_rank_onto
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
