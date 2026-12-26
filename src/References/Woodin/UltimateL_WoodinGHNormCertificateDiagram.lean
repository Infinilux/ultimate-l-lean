import UltimateL_WoodinGHRealRawTruth
import UltimateL_WoodinGHMarkedMap
import UltimateL_WoodinHCNameForward

/-! A single actual certificate oracle codes the real-named transitive
carrier. Its finite first-order tests are translated to real templates;
no code for the carrier or its parameter values is free in a template. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- In addition to quotient equality of duplicate names, the atomic
membership diagram and the literal name of every real are exact.
The carrier need not be a model of ZF. -/
structure GhNormCertificateDiagram (w R f g T H G : M.Domain) : Prop where
  sub : M.MemberSubset H R
  surj : M.IsSetSurjectiveOnto J G R T
  anchors : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x G
  evaluates : ∀ {n m} (φ : Formula 1 n) (cl : φ.FreeClosed) (_bounded : φ.IsDelta0)
    (p q : Fin m) (t : Fin n → Fin m) (v : Fin m → M.Domain) (ρ : Env M n),
    v p = f → v q = g → (∀ i, M.mem (v (t i)) R) →
    (∀ i, Rd_entry_d (v (t i)) (ρ.bound i) G) →
    (Rt_truth_d H R (gh_real_raw_t φ cl p q t) v ↔ Formula.satisfies ρ φ)

include Z in
theorem gh_norm_certificate_diagram {w R f g T N : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (trans : M.TransitiveSet T)
    (inc : M.MemberSubset R T) (fn : M.IsSetFunctionFromTo J N R T)
    (onto : M.IsSetSurjectiveOnto J N R T) :
    ∃ H G, GhNormCertificateDiagram Z w R f g T H G := by
  obtain ⟨G,gf,go,anchor⟩ := gh_marked_surjection Z real idx inc fn onto
  obtain ⟨H,P,sub,_,read,ep,wf⟩ := gh_forward_code Z real idx trans gf go
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let hne : ∃ x, M.mem x R := ⟨f,fr⟩
  let tn : Nonempty {x // M.mem x T} := ⟨⟨f,inc _ fr⟩⟩
  obtain ⟨j,jedge,_,jt⟩ := collapse_formula Z hne wf (gh_forward_congr Z wf ep) tn
  refine ⟨H,G,sub,go,anchor,?_⟩
  intro n m φ cl bounded p q t v ρ hf hg vr vg
  let L := smdl_structure_l J (R:=P) hne
  let η : Env L n := ⟨fun i => ⟨v (t i),vr i⟩,fun _=>⟨f,fr⟩⟩
  have e₁ := gh_real_raw_truth Z real idx sub read hne φ cl p q t v hf hg η (fun _ => rfl)
  have e₂ := jt φ η
  have e₃ := rt_model_delta_l trans tn bounded (image_env_l j η)
  refine e₁.trans (e₂.trans (e₃.trans (Formula.closed_env_l φ cl ?_)))
  funext i
  exact gf.1.2 (v (t i)) _ _ (jedge (η.bound i)) (vg i)

#print axioms gh_norm_certificate_diagram
end UltimateL.Intro.RankMarker