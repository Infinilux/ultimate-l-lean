import UltimateL_WoodinSteelInternalRankWitness
import UltimateL_WoodinSteelCanonicalAmbientRead
import YesMetaZFC.SetTheory.Stationary.CountableSharpSH12
import YesMetaZFC.SetTheory.Stationary.CountableRankHeight

/-! # The native chart of a genuine bounded Woodin tower
No external accessibility assumptions occur, even for ω or the measurable.
Each ordinal below the ground budget has an exact counterpart in the
internal tower rank in the common extension; every ordinal there arises
this way. The chart's source is itself a model of ZFC. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1200000 in
theorem steel_build_native_height_chart {ω η m W A : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m)
    (rank : V_d I m W) (reals : Baire_d I ω A) :
    ∃ B R a U K L ρ G, ∃ h : Cr_context_d C ω m W B R a U K η L ρ G,
      let N := cr_structure_l C h
      let E := extension_l M Z B R B G
      ∃ j : M.Domain → N.Domain, ∃ e : FullMap M E, ∃ ne : ∃ x, N.mem x (j W),
      ∃ chart : SteelHCWindow (steelSetCut (j W) ne) N E,
        (∀ x, Cr_image_d C h x (j x)) ∧
        (∀ x, Gval_d M B R B G x (e.map x)) ∧
        (∀ x, chart.inside.map x = x.val) ∧ chart.w.val = j ω ∧ chart.R.val = j A ∧
        (steelSetCut (j W) ne).Models ZFC ∧
        (∀ β, M.mem β m → ∃ p : (steelSetCut (j W) ne).Domain,
          N.mem p.val (j m) ∧ N.IsOrdinal p.val ∧ chart.out.map p = e.map β) ∧
        (∀ p : (steelSetCut (j W) ne).Domain, N.IsOrdinal p.val →
          ∃ β, M.mem β m ∧ chart.out.map p = e.map β) := by
  classical
  let kp := ZF.modelsKP Z
  obtainₛ L, range := ⟪ranₛ(η)⟫ via seq.function, seq.domain
  have fn : M.IsSetFunctionFromTo I η ω L := ⟨seq.function,seq.domain,fun i hi => by
    obtain_dep ⟨v,row⟩ := (seq.domain i).mp hi
    exact ⟨v,(range v).mpr ⟨i,row⟩,row⟩⟩
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨δ,_,row⟩ := fn.2.2 o ow
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I C
  have wm : M.mem ω m := by
    obtain_dep ⟨_,w,_,hω,hm,_,_,_⟩ := meas
    exact hω.eq_l Z.1 hw ▸ hm
  have lowL : M.MemberSubset L m := fun x hx => by
    obtain_dep ⟨i,edge⟩ := (range x).mp hx
    exact under i x edge
  obtain_dep ⟨β,βm,ub⟩ := (reg.range_bounded_of_domain_mem Z I wm (fn.mono_target_l I lowL) range).exists_bound
  obtainₛ ρ, un := ⟪⋃L⟫
  have oρ : M.IsOrdinal ρ := Structure.IsOrdinal.of_union kp un (fun x hx => meas.1.1.mem (lowL x hx))
  have below : M.mem ρ m := ordinal_down_l kp oρ meas.1.1 (b := β) (fun x hx => by
    obtain_dep ⟨v,hv,xv⟩ := (un x).mp hx
    exact (ub v hv).elim (fun eq => eq ▸ xv) (fun h => (meas.1.1.mem βm).transitive v h x xv)) βm
  have bound i v (iv : Rd_entry_d i v η) : M.mem v ρ := by
    obtain_dep ⟨k,sk,kw⟩ := hw.1.2 i (fn.input_mem_of_pairMember iv)
    obtain_dep ⟨t,tl,kt⟩ := fn.2.2 k kw
    exact (un v).mpr ⟨t,tl,seq.increasing i k v t sk.predecessor_mem iv kt⟩
  have lim : M.IsLimitOrdinal ρ := ⟨oρ,⟨δ,bound o δ row⟩,fun x hx => by
    obtain_dep ⟨a,ha,xa⟩ := (un x).mp hx
    obtain_dep ⟨i,ia⟩ := (range a).mp ha
    exact ⟨a,bound i a ia,xa⟩⟩
  obtain_dep ⟨V,low⟩ := ZF.v_exists_l I Z (meas.1.1.mem (under o δ row))
  obtain_dep ⟨K,rK⟩ := ZF.v_exists_l I Z oρ
  obtain_dep ⟨B,T,carrier,order,O,_⟩ := ft_rank_exists_l Z hw reg.isLimitOrdinal rank
  obtain_dep ⟨U,a,_,cond,_,ctx⟩ := sh14_context_l C hw fn seq.woodin
    (fun i k v b s => seq.increasing i k v b s.predecessor_mem) empty row low lim rK
    bound reg.isLimitOrdinal rank below carrier order
  have aB := (carrier a).mpr cond.1
  obtain_dep ⟨G,g,ga⟩ := internal_generic_l O enum onto aB (fun e => KP.mem_irrefl_d kp B (e ▸ aB))
  let h := ctx G g ga
  let ZE := preserves_zf_l O Z g
  obtain_dep ⟨e,ei,ef,eg,_,_,_,_,_,_,_,_,_,_,_,_,_,_,qu,iso⟩ :=
    fe_extension_bounded_l C hw rank carrier order g meas
  let N := cr_structure_l C h
  let CN := cr_models_zfc_l C h
  let ZN := ZFC.models_zf_l CN
  let IN := kp_pair_l (ZF.modelsKP ZN)
  let j := fun x => Classical.choose (cr_image_total_l C h x)
  have im x : Cr_image_d C h x (j x) := Classical.choose_spec (cr_image_total_l C h x)
  obtain_dep ⟨_,_,_,D,_,lo,map,rel,_,_⟩ := cr_rank_collapse_l C h ZE e ei ef wm reg strong qu iso
    (im ω) (im m) (im W)
  have elem {d} (φ : Formula 1 d) (closed : φ.FreeClosed) (σ : Env M d) (τ : Env N d)
      (align : ∀ i, j (σ.bound i) = τ.bound i) : Formula.satisfies τ φ ↔ Formula.satisfies σ φ :=
    (cr_ground_elementary_l C h φ closed σ τ (fun i => align i ▸ im (σ.bound i))).symm
  obtain_dep ⟨w₀,K₀,hw₀,wδ,regδ,strδ,rδ,_⟩ := seq.woodin o δ row
  have eqω := hw₀.eq_l Z.1 hw
  subst w₀
  let σ : Env M 3 := ⟨Fin.cases K₀ (Fin.cases δ (fun _ => ω)),fun _ => ω⟩
  let τ : Env N 3 := image_env_l j σ
  have truth := (elem (ft_rank_data_m (.bound 2) (.bound 1) (.bound 0))
    (ft_rank_data_m_freeClosed _ _ _ rfl rfl rfl) σ τ (fun _ => rfl)).mpr
    ((ft_rank_data_sat_l I Z.1 σ (.bound 2) (.bound 1) (.bound 0)).mpr ⟨hw,wδ,regδ,strδ,rδ⟩)
  obtain_dep ⟨hwN,above,regN,_,_⟩ := (ft_rank_data_sat_l IN ZN.1 τ (.bound 2) (.bound 1) (.bound 0)).mp truth
  let σ₂ : Env M 2 := ⟨Fin.cases ω (fun _ => A),fun _ => ω⟩
  let τ₂ : Env N 2 := image_env_l j σ₂
  have baireN : Baire_d IN (j ω) (j A) := (baire_sat_l IN ZN.1 τ₂ (.bound 0) (.bound 1)).mp
    ((elem _ (baire_free_l (𝒞 := kpair_convention_l) _ _ rfl rfl) σ₂ τ₂ (fun _ => rfl)).mpr
      ((baire_sat_l I Z.1 σ₂ (.bound 0) (.bound 1)).mpr reals))
  obtain_dep ⟨rN,tr,nb,model⟩ := cr_rank_model_l C h (im ω) (im m) (im W) wm reg strong
  let ne : ∃ x, N.mem x (j W) := nb.elim fun z => ⟨z.val,z.property⟩
  let e₀ : FullMap M (extension_l M Z B T B G) := ⟨e,ei,ef⟩
  obtain_dep ⟨s,reads⟩ := actual_tower_rank_full_chart C h rel lo.transitive nb
  have δm := (cr_image_member_l C h (im δ) (im m)).mpr (under o δ row)
  obtain_dep ⟨chart,inside,out,ww,_,aa⟩ := steel_native_rank_window ZN hwN baireN
    (ZFC.dc_l IN CN hwN) regN.isCardinal regN.isLimitOrdinal above δm rN ne s
  have height := cr_rank_height_l C h ZE e ei ef meas qu iso lo map (im W) rel
  have exactRange (x : (steelSetCut (j W) ne).Domain) (ox : N.IsOrdinal x.val) :
      ∃ β, M.mem β m ∧ chart.out.map x = e β := by
    have oy := (rel.ordinal_l C h (ZF.modelsKP ZE) tr lo.transitive (reads x)).mp ox
    have sm := (height _).mp ⟨(rel.right _).mpr ⟨x.val,reads x⟩,oy⟩
    obtain ⟨β,βm,eq⟩ := (ef _ _).mp sm
    exact ⟨β,βm,out ▸ eq.symm⟩
  refine ⟨B,T,a,U,K,L,ρ,G,h,j,e₀,ne,chart,im,eg,fun x => ?_,ww,aa,model,?_,exactRange⟩
  · rw [inside]; rfl
  · intro β βm
    obtain ⟨low,oe⟩ := (height (e β)).mpr (e₀.mem.mpr βm)
    obtain ⟨p,hp⟩ := (rel.right (e β)).mp low
    let y : (steelSetCut (j W) ne).Domain := ⟨p,(rel.left p).mpr ⟨e β,hp⟩⟩
    have ord := (rel.ordinal_l C h (ZF.modelsKP ZE) tr lo.transitive hp).mpr oe
    have py := ZF.v_ordinal_height_l ZN rN ord y.property
    exact ⟨y,py,ord,out ▸ (rel.compare _ _ _ _ (reads y) hp).1.mp rfl⟩

#print axioms steel_build_native_height_chart
end UltimateL.Intro.WeakCollapse
