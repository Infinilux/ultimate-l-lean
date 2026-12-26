import UBRelativeDegreeCone
import UltimateL_WoodinHCPackedAnchor
import UltimateL_WoodinGHCanonicalTest
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- One actual real is a relative constructibility upper bound of any
internal omega-indexed sequence of reals. Its canonical rows are read
in each relative real universe, not assumed to be in it. -/
theorem relative_pack_sequence {w R S F : M.Domain} (real : Baire_d J w R)
    (fn : Fn0_d w R F) :
    ∃ c,M.mem c R ∧ ∀ i a,Rd_entry_d i a F → RelLe S a c := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨c,cr,rows⟩ := gh_encode_packed_chart Z real idx (fn0_function_l (ZF.modelsKP Z) fn)
  obtain ⟨T,t⟩ := seed_exists Z S c
  let U := la_model_zf_l T Z t.transitive
  let I := kp_pair_l (ZF.modelsKP U)
  let e : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let c' : (relativeModel Z T).Domain := ⟨c,t.contains_right Z⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega U
  have eq : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full U (ZF.modelsKP Z) vw)).symm
  obtain ⟨f',g',ii⟩ := kc_index_exists_l U vw
  have ii' := eq ▸ ii.image_l U Z e.map e.inj e.full vw
  obtain ⟨ef,eg⟩ := gh_index_unique Z ii' idx
  have mf : M.IsSetFunctionFromTo J (e.map c') (e.map v) (e.map v) := by rw [eq]; exact (real.2 c).mp cr
  have cf := fn0_of_function_l (ZF.modelsKP U) (function_down Z U e mf)
  refine ⟨c,cr,?_⟩
  intro i a ia
  obtain ⟨iw,ro⟩ := (rows i a).mp ia
  obtain ⟨j,jw,rfl⟩ := (e.full v i).mp (eq.symm ▸ iw)
  obtain ⟨a',ar⟩ := gh_packed_row_exists U vw ii cf jw
  let ρ : Env (relativeModel Z T) 6 := ⟨fun i => [v,f',g',c',j,a'].get i,fun _ => a'⟩
  have moved := (ghPackedRow_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    ((delta0_image_l e.map e.inj e.full (ghPackedRow_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ).mp
      ((ghPackedRow_sat_l U.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr ar))
  change GhPackedRow (e.map v) (e.map f') (e.map g') c (e.map j) a'.val at moved
  rw [eq,ef,eg] at moved
  exact (rel_le_seed Z t).mpr ((gh_packed_row_unique Z moved ro) ▸ a'.property)

#print axioms relative_pack_sequence
end UltimateL.HODSeat.RelativeDegree
