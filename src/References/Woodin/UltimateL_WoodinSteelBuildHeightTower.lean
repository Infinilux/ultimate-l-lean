import UltimateL_WoodinSteelRawTowerHeight
import YesMetaZFC.SetTheory.Stationary.CountableSharpSH12

/-! # Build the actual height-reaching tower and its source map

The first auxiliary generic, rank collapse, and height matches are constructed
from a countable ground and the Woodin sequence below its accessible measurable.
The result retains the raw tower predicate, not just an abstract elementary
extension (which the identity extension could satisfy). -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1200000 in
theorem steel_build_height_tower {ω η m W A : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (good : Acc M.mem m)
    (rank : V_d I m W) (reals : Baire_d I ω A) :
    ∃ B R a U K L ρ G, ∃ h : Cr_context_d C ω m W B R a U K η L ρ G,
      ∃ j : M.Domain → (cr_structure_l C h).Domain,
      ∃ core : SteelNativeHCCore (cr_structure_l C h),
        (∀ x, Cr_image_d C h x (j x)) ∧
        (∀ {d} (φ : Formula 1 d), φ.FreeClosed → ∀ (σ : Env M d) (τ : Env (cr_structure_l C h) d),
          (∀ i, j (σ.bound i) = τ.bound i) → (Formula.satisfies τ φ ↔ Formula.satisfies σ φ)) ∧
        core.w = j ω ∧ core.R = j A ∧ core.χ = j m ∧
        SteelCodeMatch (j m) m ∧ Acc (cr_structure_l C h).mem (j W) ∧
        ∀ β, M.mem β m → ∃ p, (cr_structure_l C h).mem p (j m) ∧
          (cr_structure_l C h).IsOrdinal p ∧ SteelCodeMatch p β := by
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
  obtain_dep ⟨e,ei,ef,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,qu,iso⟩ :=
    fe_extension_bounded_l C hw rank carrier order g meas
  let N := cr_structure_l C h
  let CN := cr_models_zfc_l C h
  let ZN := ZFC.models_zf_l CN
  let IN := kp_pair_l (ZF.modelsKP ZN)
  let j := fun x => Classical.choose (cr_image_total_l C h x)
  have im x : Cr_image_d C h x (j x) := Classical.choose_spec (cr_image_total_l C h x)
  obtain_dep ⟨_,_,_,_,_,lo,map,rel,_,_⟩ := cr_rank_collapse_l C h ZE e ei ef wm reg strong qu iso
    (im ω) (im m) (im W)
  obtain_dep ⟨t,it,_,matched,ab,covers⟩ := steel_raw_tower_reaches_measurable C h ZE ⟨e,ei,ef⟩
    meas good qu iso lo map (im W) rel
  have eq : t = j m := cr_to_high_injective_l Z h.order h.generic ω η
    ((ft_image_eq_l Z h.order h.generic (fun _ hp => ft_generic_point_l Z h.carrier h.generic hp) it (im m)).mpr rfl)
  subst t
  have elem {d} (φ : Formula 1 d) (closed : φ.FreeClosed) (σ : Env M d) (τ : Env N d)
      (align : ∀ i, j (σ.bound i) = τ.bound i) : Formula.satisfies τ φ ↔ Formula.satisfies σ φ :=
    (cr_ground_elementary_l C h φ closed σ τ (fun i => align i ▸ im (σ.bound i))).symm
  let σ : Env M 3 := ⟨Fin.cases W (Fin.cases m (fun _ => ω)),fun _ => ω⟩
  let τ : Env N 3 := image_env_l j σ
  have truth := (elem (ft_rank_data_m (.bound 2) (.bound 1) (.bound 0))
    (ft_rank_data_m_freeClosed _ _ _ rfl rfl rfl) σ τ (fun _ => rfl)).mpr
    ((ft_rank_data_sat_l I Z.1 σ (.bound 2) (.bound 1) (.bound 0)).mpr ⟨hw,wm,reg,strong,rank⟩)
  obtain_dep ⟨hwN,above,regN,_,_⟩ := (ft_rank_data_sat_l IN ZN.1 τ (.bound 2) (.bound 1) (.bound 0)).mp truth
  let σ₂ : Env M 2 := ⟨Fin.cases ω (fun _ => A),fun _ => ω⟩
  let τ₂ : Env N 2 := image_env_l j σ₂
  have baireN : Baire_d IN (j ω) (j A) := (baire_sat_l IN ZN.1 τ₂ (.bound 0) (.bound 1)).mp
    ((elem _ (baire_free_l (𝒞 := kpair_convention_l) _ _ rfl rfl) σ₂ τ₂ (fun _ => rfl)).mpr
      ((baire_sat_l I Z.1 σ₂ (.bound 0) (.bound 1)).mpr reals))
  let core : SteelNativeHCCore N := ⟨ZN,j ω,j A,j m,hwN,baireN,ZFC.dc_l IN CN hwN,regN.isCardinal,
    regN.isLimitOrdinal,above,matched.choose⟩
  exact ⟨B,T,a,U,K,L,ρ,G,h,j,core,im,fun φ closed σ τ align => elem φ closed σ τ align,
    rfl,rfl,rfl,matched,ab,covers⟩

#print axioms steel_build_height_tower
end UltimateL.Intro.WeakCollapse
