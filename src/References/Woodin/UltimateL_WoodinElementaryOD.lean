import UltimateL_WoodinADCapture
import UltimateL_CaptureImage

/-! Transport the unique-definition assertion used in Goldberg--Hathaway 9.3
between **different** decoded transitive structures. The parameter in the
ordinal definition is quantified *inside* the transported formula. In
particular it need not be in the image of the elementary map. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private def hasOrdinalDefinition (φ : Formula 1 2) : Formula 1 1 :=
  .existsE (.conj (Formula.isOrdinal .newest)
    (.forallE (.iff (φ.rename Fin.castSucc) (Formula.extensionalEq .newest (.bound 2)))))

private theorem hasOrdinalDefinition_closed (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (hasOrdinalDefinition φ).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ rfl, (Definitional.Formula.freeClosed_rename _ _).mpr cl,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩⟩

private def oneEnv (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩

private theorem read_def_on (K : M.Models KP) {Y : M.Domain}
    (tr : M.TransitiveSet Y) (nc : Nonempty {x // M.mem x Y})
    (x : (rt_model_l Y nc).Domain) :
    DefinedOn (M := M) Y x.val ↔ ∃ φ : Formula 1 2, φ.FreeClosed ∧
      Formula.satisfies (oneEnv (M := rt_model_l Y nc) x) (hasOrdinalDefinition φ) := by
  let D := rt_model_l Y nc
  let ρ := oneEnv (M := D) x
  have read (φ : Formula 1 2) (cl : φ.FreeClosed) (q y : D.Domain) (z : M.Domain) :=
    sc_relative_sat_l tr nc φ cl
      (Env.reindex ((ρ.push q).push y) Fin.castSucc)
      (((⟨fun i => [q.val,z].get i, fun _ => q.val⟩ : Env M 2).push y.val).push Y)
      .newest (fun i => .bound i.succ.castSucc) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  constructor
  · rintro ⟨_, q, oq, hq, φ, cl, law⟩
    refine ⟨φ,cl,?_⟩
    simp only [hasOrdinalDefinition, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isOrdinal_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l K.1 tr nc), Formula.satisfies_rename]
    let a : D.Domain := ⟨q,hq⟩
    refine ⟨a,rt_ordinal_l tr nc a oq,fun y => ?_⟩
    exact (read φ cl a y q).symm.trans ((law y.val y.property q).trans
      ⟨Subtype.ext, congrArg Subtype.val⟩)
  · rintro ⟨φ, cl, h⟩
    simp only [hasOrdinalDefinition, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isOrdinal_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l K.1 tr nc), Formula.satisfies_rename] at h
    obtain ⟨q,oq,law⟩ := h
    refine ⟨x.property,q.val,(rt_ordinal_iff_l tr nc K q).mp oq,q.property,φ,cl,?_⟩
    intro y hy z
    let b : D.Domain := ⟨y,hy⟩
    exact (read φ cl q b z).trans ((show _ ↔ b = x from law b).trans
      ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext (show b.val = x.val from eq)⟩)

/-- Invariance of local OD of the specified element along an elementary
map of the decoded transitive layers. Neither surjectivity, nor fullness,
nor an ordinal preimage requirement, nor ZF in the layers is needed. -/
theorem definedOn_iff_elementary_layers
    (K : M.Models KP) (K' : N.Models KP) {Y : M.Domain} {Y' : N.Domain}
    (tr : M.TransitiveSet Y) (tr' : N.TransitiveSet Y')
    (ne : Nonempty {y // M.mem y Y}) (ne' : Nonempty {y // N.mem y Y'})
    {j : (rt_model_l Y ne).Domain → (rt_model_l Y' ne').Domain}
    (el : Elementary (rt_model_l Y ne) (rt_model_l Y' ne') j)
    (x : (rt_model_l Y ne).Domain) :
    DefinedOn (M := M) Y x.val ↔ DefinedOn (M := N) Y' (j x).val := by
  rw [read_def_on K tr ne x, read_def_on K' tr' ne' (j x)]
  constructor
  · rintro ⟨φ,cl,h⟩
    exact ⟨φ,cl,(el _ (hasOrdinalDefinition_closed φ cl) _ _ (fun _ => rfl)).mpr h⟩
  · rintro ⟨φ,cl,h⟩
    exact ⟨φ,cl,(el _ (hasOrdinalDefinition_closed φ cl) _ _ (fun _ => rfl)).mp h⟩

#print axioms definedOn_iff_elementary_layers

section Capture
variable (Z : M.Models ZF) {w R A S : M.Domain}
    (s : Seed (M := M) A R S)
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Once the decoded comparison points to the specified real, use only
ordinal parameters to capture it. No ordinal preimage or definition from
the seed A is passed into the target HOD. The comparison itself and the
ZF height condition are hypotheses, not conclusions of this lemma. -/
theorem capture_from_elementary_ad_layer {Γ Y : M.Domain} {U : N.Domain}
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) (ha : M.mem A Γ)
    (ad : AD_d J) (d : RankCut W) (k : (d.model W).Models ZF)
    (level : Ja_d (M := M) S d.α.val Y) (kn : N.Models KP)
    (tu : N.TransitiveSet U) (ne : Nonempty {y // M.mem y Y})
    (nu : Nonempty {y // N.mem y U})
    {j : (rt_model_l Y ne).Domain → (rt_model_l U nu).Domain}
    (el : Elementary (rt_model_l Y ne) (rt_model_l U nu) j)
    (x : (rt_model_l Y ne).Domain) (hx : M.mem x.val R)
    (defn : DefinedOn (M := N) U (j x).val) : RealCapture Z R Γ x.val :=
  capture_at_ad_height Z s real good ha hx ad d k level
    ((definedOn_iff_elementary_layers (ZF.modelsKP Z) kn
      (ja_transitive_l S (ZF.models_kpi_l Z) s.transitive level.2)
      tu ne nu el x).mpr defn)

#print axioms capture_from_elementary_ad_layer
end Capture

end UltimateL.Intro.RankMarker
