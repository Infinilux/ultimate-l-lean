import UBPointedPrefix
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
set_option maxHeartbeats 1800000

/-- Overwrite a literal finite prefix of an infinite real. -/
theorem vp_overwrite_prefix {w n p f : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (pf : M.IsSetFunctionFromTo J p n w) (ff : M.IsSetFunctionFromTo J f w w) :
    ∃ g,M.IsSetFunctionFromTo J g w w ∧
      ∀ i a,Rd_entry_d i a g ↔ M.mem i w ∧
        ((M.mem i n ∧ Rd_entry_d i a p) ∨ (¬ M.mem i n ∧ Rd_entry_d i a f)) := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  have _ := nw
  obtainₛ (point) g,gf,gr := ⟪i ∈ w ↦ a ∈ w |
    (i ∈ n ∧ rd_entry0_sat_l(i,a,p)) ∨ (i ∉ n ∧ rd_entry0_sat_l(i,a,f))⟫ using J
  case value =>
    intro i iw
    by_cases ni : M.mem i n
    · obtain ⟨a,aw,ia⟩ := pf.2.2 i ni
      exact ⟨a,aw,.inl ⟨ni,ia⟩,fun b h=>h.elim (fun h=>pf.1.2 i a b ia h.2) (fun h=>(h.1 ni).elim)⟩
    · obtain ⟨a,aw,ia⟩ := ff.2.2 i iw
      exact ⟨a,aw,.inr ⟨ni,ia⟩,fun b h=>h.elim (fun h=>(ni h.1).elim) (fun h=>ff.1.2 i a b ia h.2)⟩
  exact ⟨g,gf,gr⟩

/-- If two reals agree beyond one actual finite prefix, one is
constructible from the other relative to any ordinal code. No
standardness of the finite domain is required. -/
theorem vp_tail_rel_le {w R S f g n : M.Domain}
    (real : Baire_d J w R) (fr : M.mem f R) (gr : M.mem g R) (nw : M.mem n w)
    (tail : ∀ i,M.mem i w → ¬ M.mem i n → ∀ a,Rd_entry_d i a f ↔ Rd_entry_d i a g) :
    RelLe (M:=M) S f g := by
  obtain ⟨U,su⟩ := seed_exists Z S g
  let W := la_model_zf_l U Z su.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap (relativeModel Z U) M := ⟨Subtype.val,(la_inner_l Z su.transitive).inj,(la_inner_l Z su.transitive).full⟩
  let v : (relativeModel Z U).Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩
  let n0 : (relativeModel Z U).Domain := ⟨n,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive ((real.1.isOrdinal K).mem nw)⟩
  let g0 : (relativeModel Z U).Domain := ⟨g,su.contains_right Z⟩
  have vv := la_omega_l U Z su.transitive real.1
  have gg := function_down Z W e (show M.IsSetFunctionFromTo J (e.map g0) (e.map v) (e.map v) from (real.2 g).mp gr)
  obtain ⟨p,pf,pc,_⟩ := ds_prefix_l J Z real.1 ((real.2 f).mp fr) nw
  obtain ⟨p0,pe⟩ := finite_natural_history_image Z W e vv nw (fn0_of_function_l K pf)
  have pp : (relativeModel Z U).IsSetFunctionFromTo I p0 n0 v :=
    function_down Z W e (show M.IsSetFunctionFromTo J (e.map p0) (e.map n0) (e.map v) from pe.symm ▸ pf)
  obtain ⟨h,hf,read⟩ := vp_overwrite_prefix W vv (show (relativeModel Z U).mem n0 v from nw) pp gg
  have hfm := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
  have fw i a : Rd_entry_d i a (e.map h) → Rd_entry_d i a f := by
      intro ia
      obtain ⟨i0,i0w,rfl⟩ := (e.full v i).mp (hfm.input_mem_of_pairMember ia)
      obtain ⟨a0,aw,rfl⟩ := (e.full v a).mp (hfm.output_mem_of_pairMember ia)
      obtain ⟨_,rr⟩ := (read i0 a0).mp ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mpr ia)
      rcases rr with ⟨in',ip⟩|⟨ni,ig⟩
      · exact ((pc.2 _ _).mp (pe ▸ (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ip)).2
      · exact (tail _ (e.mem.mpr i0w) (fun h=>ni (e.mem.mp h)) _).mpr
          ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ig)
  have law i a : Rd_entry_d i a (e.map h) ↔ Rd_entry_d i a f := by
    refine ⟨fw i a,fun fa=>?_⟩
    obtain ⟨b,_,ib⟩ := hfm.2.2 i (((real.2 f).mp fr).input_mem_of_pairMember fa)
    exact (((real.2 f).mp fr).1.2 i b a (fw i b ib) fa) ▸ ib
  have eq := hfm.1.1.eq_of_pairMember_iff Z.1 ((real.2 f).mp fr).1.1 law
  exact (rel_le_seed Z su).mpr (eq ▸ h.property)

#print axioms vp_overwrite_prefix
#print axioms vp_tail_rel_le
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
