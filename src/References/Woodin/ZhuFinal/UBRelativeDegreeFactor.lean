import UBRelativeDegreeNonprincipal
import UltimateL_WoodinGHStableSequence
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- A degree is literally the Baire set of its relative universe, an
object of that universe even though the ambient reals are not all there. -/
theorem relative_degree_is_inner_reals {w R S x T d : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M:=M) S x T) (deg : RelDegree R S x d) :
    let U := la_model_zf_l T Z seed.transitive
    ∃ (v r : (relativeModel Z T).Domain),
      v.val=w ∧ r.val=d ∧ Baire_d (kp_pair_l (ZF.modelsKP U)) v r := by
  intro U
  let e : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega U
  have eq : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full U K vw)).symm
  obtain ⟨r,br⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP U)) U vw
  have same : r.val=d := Z.1.eq_of_same_members _ _ fun a => by
    constructor
    · intro ar
      obtain ⟨b,bb,rfl⟩ := (e.full r a).mp ar
      have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
        e.map e.inj e.full ((br.2 b).mp bb)
      exact (deg b.val).mpr ⟨(real.2 b.val).mpr (eq ▸ fn),(rel_le_seed Z seed).mpr b.property⟩
    · intro ad
      obtain ⟨ar,le⟩ := (deg a).mp ad
      let a' : (relativeModel Z T).Domain := ⟨a,(rel_le_seed Z seed).mp le⟩
      have fn : M.IsSetFunctionFromTo J (e.map a') (e.map v) (e.map v) := by rw [eq]; exact (real.2 a).mp ar
      exact e.mem.mpr ((br.2 a').mpr (function_down Z U e fn))
  exact ⟨v,r,eq,same,br⟩

/-- Canonical factor: L(S,d)=L(S,x) for every actual representative x
of the degree d. No selection of any representative over a family. -/
theorem relative_degree_factor {w R S x T d U : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R)
    (seed : Seed (M:=M) S x T) (deg : RelDegree R S x d)
    (factor : Seed (M:=M) S d U) :
    ∀ a,La_d T a ↔ La_d U a := by
  obtain ⟨v,r,_,eq,_⟩ := relative_degree_is_inner_reals Z real seed deg
  have dx : La_d T d := eq ▸ r.property
  have xu : La_d U x := la_transitive_l U (ZF.models_kpi_l Z) factor.transitive
    (factor.contains_right Z) ((deg x).mpr ⟨xr,rel_le_refl Z S x⟩)
  exact fun a => ⟨seed_mono_both Z seed (factor.contains_left Z) xu factor.transitive,
    seed_mono_both Z factor (seed.contains_left Z) dx seed.transitive⟩

/-- There cannot be a model-internal function selecting a real
representative of the relative degree on a measure-one set. -/
theorem relative_no_representative_selector {w R S D U : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (maximal : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (nonpr : Ed_nonprincipal_d U) :
    ¬ ∃ B F,M.mem B U ∧ M.IsSetFunction J F ∧ ∀ d,M.mem d B →
      ∃ x,M.mem x R ∧ Rd_entry_d d x F ∧ RelDegree R S x d := by
  rintro ⟨B,F,bu,fn,choose⟩
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M:=M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨C,y,cu,cb,same⟩ := gh_stable_sequence Z real.1 dc maximal cc bu pool (F:=F)
    (fun d db => by
      obtain ⟨x,xr,dx,_⟩ := choose d db
      exact ⟨x,dx,fn0_of_function_l K ((real.2 x).mp xr)⟩) fn.2
  obtain ⟨d,dd⟩ := maximal.2.1 C cu
  obtain ⟨x,xr,dx,degree⟩ := choose d (cb d dd)
  obtain rfl := fn.2 d y x (same d dd) dx
  have eq : ∀ z,M.mem z C ↔ z=d := by
    intro z
    constructor
    · intro zc
      obtain ⟨q,qr,zq,deg⟩ := choose z (cb z zc)
      obtain rfl := fn.2 z y q (same z zc) zq
      exact (relative_degree_eq Z xr xr deg degree).mpr ⟨rel_le_refl Z S y,rel_le_refl Z S y⟩
    · intro h
      exact h.symm ▸ dd
  exact nonpr d C eq cu

#print axioms relative_degree_is_inner_reals
#print axioms relative_degree_factor
#print axioms relative_no_representative_selector
end UltimateL.HODSeat.RelativeDegree
