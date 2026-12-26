import UBMaximalOrdinalDense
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
set_predicate VpInvariant / vpInvariant_m (S f) in M using Z.1,K :=
  ⟪∀ x y i j,rd_entry0_sat_l(x,i,f) → rd_entry0_sat_l(y,j,f) → VpDegreeEquiv(S,x,y) → i = j⟫
set_predicate VpDegreeFactor / vpDegreeFactor_m (R S D f g) in M using Z.1,K :=
  ⟪∀ x ∈ R,∀ d ∈ D,RelDegree(R,S,x,d) → ∀ i,rd_entry0_sat_l(x,i,f) ↔ rd_entry0_sat_l(d,i,g)⟫
set_predicate VpInvEq / vpInvEq_m (R S f g) in M using Z.1,K :=
  ⟪∃ c ∈ R,∀ x ∈ R,RelLe(S,c,x) →
    ∃ i j,rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(x,j,g) ∧ i = j⟫
set_predicate VpInvLt / vpInvLt_m (R S f g) in M using Z.1,K :=
  ⟪∃ c ∈ R,∀ x ∈ R,RelLe(S,c,x) →
    ∃ i j,rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(x,j,g) ∧ i ∈ j⟫
include Z in
theorem vp_invariant_factor {R S D f γ : M.Domain}
    (space : RelDegreeSpace R S D)
    (ff : M.IsSetFunctionFromTo J f R γ)
    (inv : VpInvariant (M:=M) S f) :
    ∃ g,M.IsSetFunctionFromTo J g D γ ∧ VpDegreeFactor (M:=M) R S D f g := by
  obtainₛ (point) g,gf,read := ⟪d ∈ D ↦ i ∈ γ | ∃ x ∈ R,RelDegree(R,S,x,d) ∧ rd_entry0_sat_l(x,i,f)⟫ using J
  case value =>
    intro d dd
    obtain ⟨x,xr,xd⟩ := (space d).mp dd
    obtain ⟨i,ig,xi⟩ := ff.2.2 x xr
    refine ⟨i,ig,⟨x,xr,xd,xi⟩,?_⟩
    rintro j ⟨y,yr,yd,yj⟩
    exact Z.1.eq_of_same_members _ _ (inv x y i j xi yj ((relative_degree_eq Z xr yr xd yd).mp rfl))
  refine ⟨g,gf,?_⟩
  intro x xr d dd xd i
  constructor
  · intro xi
    exact (read d i).mpr ⟨dd,x,xr,xd,xi⟩
  · intro di
    obtain ⟨_,y,yr,yd,yi⟩ := (read d i).mp di
    obtain ⟨j,_,xj⟩ := ff.2.2 x xr
    exact (Z.1.eq_of_same_members _ _ (inv x y j i xj yi ((relative_degree_eq Z xr yr xd yd).mp rfl))) ▸ xj

/-- Pulling the invariant ordinal comparison back from the degree
ultrafilter gives exactly the original real cone comparison. -/
theorem vp_factor_compare {R S D U f g h k γ : M.Domain}
    (space : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (hf : VpDegreeFactor (M:=M) R S D f h)
    (kg : VpDegreeFactor (M:=M) R S D g k)
    (hfn : M.IsSetFunctionFromTo J h D γ) (kfn : M.IsSetFunctionFromTo J k D γ) :
    (Rp_eq_d γ U h k ↔ VpInvEq (M:=M) R S f g) ∧
    ((∃ A,M.mem A U ∧ ∀ d,M.mem d A → Rq_point_d γ h k d) ↔ VpInvLt (M:=M) R S f g) := by
  constructor
  · constructor
    · rintro ⟨A,au,law⟩
      obtain ⟨sub,c,cr,cone⟩ := (martin A).mp au
      refine ⟨c,cr,fun x xr cx=>?_⟩
      obtain ⟨d,xd⟩ := relative_degree Z R S x
      have da := cone x xr d cx xd
      obtain ⟨i,ig,hi,ki⟩ := law d da
      have dd := sub d da
      exact ⟨i,i,(hf x xr d dd xd i).mpr hi,(kg x xr d dd xd i).mpr ki,fun _=>Iff.rfl⟩
    · rintro ⟨c,cr,law⟩
      obtainₛ A,ar := ⟪d ∈ D | ∃ i ∈ γ,rd_entry0_sat_l(d,i,h) ∧ rd_entry0_sat_l(d,i,k)⟫
      have au : M.mem A U := (martin A).mpr ⟨fun d da=>((ar d).mp da).1,c,cr,fun x xr d cx xd=>by
        obtain ⟨i,j,fi,gj,ij⟩ := law x xr cx
        obtain rfl := Z.1.eq_of_same_members i j ij
        have dd := (space d).mpr ⟨x,xr,xd⟩
        have hi := (hf x xr d dd xd i).mp fi
        exact (ar d).mpr ⟨dd,i,hfn.output_mem_of_pairMember hi,hi,(kg x xr d dd xd i).mp gj⟩⟩
      exact ⟨A,au,fun d da=>((ar d).mp da).2⟩
  · constructor
    · rintro ⟨A,au,law⟩
      obtain ⟨sub,c,cr,cone⟩ := (martin A).mp au
      refine ⟨c,cr,fun x xr cx=>?_⟩
      obtain ⟨d,xd⟩ := relative_degree Z R S x
      have da := cone x xr d cx xd
      obtain ⟨i,ig,j,jg,hi,kj,ij⟩ := law d da
      have dd := sub d da
      exact ⟨i,j,(hf x xr d dd xd i).mpr hi,(kg x xr d dd xd j).mpr kj,ij⟩
    · rintro ⟨c,cr,law⟩
      obtainₛ A,ar := ⟪d ∈ D | Rq_point_d(γ,h,k,d)⟫
      have au : M.mem A U := (martin A).mpr ⟨fun d da=>((ar d).mp da).1,c,cr,fun x xr d cx xd=>by
        obtain ⟨i,j,fi,gj,ij⟩ := law x xr cx
        have dd := (space d).mpr ⟨x,xr,xd⟩
        have hi := (hf x xr d dd xd i).mp fi
        have kj := (kg x xr d dd xd j).mp gj
        exact (ar d).mpr ⟨dd,i,hfn.output_mem_of_pairMember hi,j,kfn.output_mem_of_pairMember kj,hi,kj,ij⟩⟩
      exact ⟨A,au,fun d da=>((ar d).mp da).2⟩

/-- One ground ordinal rank table covers ALL invariant ordinal functions;
the quotient wellorder is actual internal wellfoundedness from DC and CC. -/
theorem vp_invariant_rank {w R S P γ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : M.IsFunctionSpace J P R γ)
    (ord : M.IsOrdinal γ) (ne : ∃ o,M.mem o γ) :
    ∃ I δ Q, M.IsOrdinal δ ∧
      (∀ f,M.mem f I ↔ M.mem f P ∧ VpInvariant (M:=M) S f) ∧
      M.IsSetFunctionFromTo J Q I δ ∧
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
  refine ⟨I,δ,Q,rank.ordinal,ir,qf,?_⟩
  intro f g a b fa gb
  obtain ⟨_,h,hg,hfac,ha⟩ := (read f a).mp fa
  obtain ⟨_,k',kg,kfac,kb⟩ := (read g b).mp gb
  obtain ⟨eq,lt⟩ := vp_factor_compare Z ds ul hfac kfac ((rank.space h).mp hg) ((rank.space k').mp kg)
  exact ⟨(rank.read h k' a b ha kb).1.trans eq,(rank.read h k' a b ha kb).2.trans lt⟩
#print axioms vp_invariant_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
