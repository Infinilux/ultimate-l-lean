import UBDerivedWoodinClockDense
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2400000

set_predicate VpClockAt / vpClockAt_m (g H i a) in E using ZE,ZE.1,I :=
  ⟪∃ s,Formula.satisfies_isRestriction_iff(s,g,i)∧rd_entry0_sat_l(s,a,H)⟫

set_predicate VpClockSequence / vpClockSequence_m (g H w B) in E using ZE,ZE.1,I :=
  ⟪∀p,p∈B↔∃i∈w,∃a,kpair0_sat_l(p,i,a)∧VpClockAt(g,H,i,a)⟫

include Z ZE in
/-- The actual prefix clock sequence is one literal function in the
final HOD. Every finite prefix of the genuine degree generic is an
old finite set-function, by the native finite-sequence image theorem. -/
theorem vp_clock_branch_sequence (e : FullMap M E) {w D F H lam : M.Domain} {g T : E.Domain}
    (hw:M.IsOmega w) (ol:M.IsOrdinal lam)
    (space:Fseq_space_d J w D F)
    (gf:E.IsSetFunctionFromTo I g (e.map w) (e.map D))
    (hf:M.IsSetFunctionFromTo J H F lam)
    (go:Ob_d T g) (Ho:Ob_d T (e.map H)) :
    ∃ B,E.IsSetFunctionFromTo I B (e.map w) (e.map lam)∧Hb_d T B∧
      ∀s n a,M.IsSetFunctionFromTo J s n D→M.mem n w→E.MemberSubset (e.map s) g→
        Rd_entry_d s a H→Rd_entry_d (e.map n) (e.map a) B := by
  have hw' := image_omega_kp_l e.map e.inj e.full Z KE hw
  have ol' := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp ol
  have hfe := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full hf
  let ew := e.map w
  let eH := e.map H
  let el := e.map lam
  let ρ : Env E 2 := ⟨fun i=>[g,eH].get i,fun _=>g⟩
  let φ : BinarySchema 2 := ⟨closedₛ vpClockAt_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i a : φ.denote ρ i a↔VpClockAt ZE g eH i a := by
    simp only [φ,schema_eval,vpClockAt_sat_l ZE]; rfl
  obtain ⟨B,bf,br⟩ := ZF.exists_setFunctionFromTo_of_denote ZE I φ ρ (source:=ew) (target:=el)
    (fun i iw=>by
      obtain ⟨s,cut⟩ := ZF.exists_restriction ZE I g i
      have fs := cut.isSetFunctionFromTo gf (hw'.transitive KE i iw)
      obtain ⟨n,s₀,nw,sf,_,seq⟩ := image_finite_function_pull_l Z ZE e.map e.inj e.full hw hw' iw fs
      have sf' := (space s₀).mpr ⟨n,nw,sf⟩
      obtain ⟨a,al,sa⟩ := hfe.2.2 s (seq ▸ e.mem.mpr sf')
      exact ⟨a,(read i a).mpr ⟨s,cut,sa⟩⟩)
    (fun i _ a b ha hb=>by
      obtain ⟨s,cut,sa⟩ := (read i a).mp ha
      obtain ⟨s',cut',sb⟩ := (read i b).mp hb
      obtain rfl := cut.eq ZE.1 cut'
      exact hfe.1.2 s a b sa sb)
    (fun i a _ ha=>by obtain ⟨s,_,sa⟩ := (read i a).mp ha; exact hfe.output_mem_of_pairMember sa)
  have law : VpClockSequence ZE g eH ew B := by
    intro p
    constructor
    · intro pb
      obtain ⟨i,a,pair⟩ := bf.1.1 p pb
      obtain ⟨iw,ath⟩ := (br i a).mp ⟨p,pair,pb⟩
      exact ⟨i,iw,a,pair,(read i a).mp ath⟩
    · rintro ⟨i,iw,a,pair,ath⟩
      obtain ⟨q,qp,qb⟩ := (br i a).mpr ⟨iw,(read i a).mpr ath⟩
      exact kpair_unique_l E ZE.1 qp pair ▸ qb
  let ψ : UnarySchema 3 := ⟨closedₛ vpClockSequence_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let η : Env E 3 := ⟨fun i=>[g,eH,ew].get i,fun _=>g⟩
  have bo : Ob_d T B := by
    apply ob_closed_l ZE T ψ η (Fin.cases go (Fin.cases Ho (Fin.cases
      (ob_ordinal_l ZE T (hw'.isOrdinal KE)) (fun i=>i.elim0))))
    intro B'
    have rd : ψ.denote η B'↔VpClockSequence ZE g eH ew B' := by
      simp only [ψ,schema_eval,vpClockSequence_sat_l ZE]; rfl
    exact rd.trans ⟨fun h=>ZE.1.eq_of_same_members _ _ fun p=>(h p).trans (law p).symm,
      fun eq=>eq.symm ▸ law⟩
  have bh : Hb_d T B := by
    apply ha_of_members_l ZE (oa_bracket_l.mpr bo)
    intro p pb
    obtain ⟨i,iw,a,pair,ath⟩ := (law p).mp pb
    have al := bf.output_mem_of_pairMember ((br i a).mpr ⟨iw,(read i a).mpr ath⟩)
    exact ha_kpair_l ZE (ha_ordinal_l ZE false T ((hw'.isOrdinal KE).mem iw))
      (ha_ordinal_l ZE false T (ol'.mem al)) pair
  refine ⟨B,bf,bh,?_⟩
  intro s n a sn nw ss sa
  have sn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sn
  have cut := (ds_restrict_iff_l I sn' gf.1).mpr ss
  have sa' := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 s a H).mp sa
  exact (br (e.map n) (e.map a)).mpr ⟨e.mem.mpr nw,(read _ _).mpr ⟨e.map s,cut,sa'⟩⟩

#print axioms vp_clock_branch_sequence
end UltimateL.HODSeat.RelativeDegree.Vopenka
