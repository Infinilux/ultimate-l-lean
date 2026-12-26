import UltimateL_WoodinGHWoodinProductPairHull
import UltimateL_WoodinGHWoodinProjectionFormula

/-! A witness, not just the old code, is present in the paired-name
extension. Rebuild its paired real canonically *there* and use genuine
two-way wide-code reading at these actual old arguments. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP V)

theorem witness_pull (e : FullMap N M) (onto : ∀ o, M.IsOrdinal o → ∃ p, e.map p=o)
    {w S c f g x y : N.Domain} {t : M.Domain} (hw : N.IsOmega w)
    (idx : Kc_index_d J (e.map w) (e.map f) (e.map g))
    (xf : Fn0_d (e.map w) (e.map w) (e.map x)) (yf : Fn0_d (e.map w) (e.map w) (e.map y))
    (pair : GhCodePair (e.map w) (e.map f) (e.map g) (e.map x) (e.map y) t)
    (rd : GhWideCodeRead Z (e.map w) (e.map S) (e.map c) t) :
    ∃ Y Q, Fn0_d w w Y ∧ GhCodePair w f g x Y Q ∧ GhWideCodeRead V w S c Q := by
  have hw' := image_omega_kp_l e.map e.inj e.full V (ZF.modelsKP Z) hw
  obtain ⟨p,q,ind⟩ := kc_index_exists_l V hw
  obtain ⟨pEq,qEq⟩ := gh_index_unique Z (ind.image_l V Z e.map e.inj e.full hw) idx
  obtain rfl : p=f := e.inj pEq
  obtain rfl : q=g := e.inj qEq
  have y' := (rq_fn_image_l V Z e.map e.inj e.full w w y).mpr yf
  obtain ⟨a,pa⟩ := gh_codePair_exists V hw ind ((rq_fn_image_l V Z e.map e.inj e.full w w x).mpr xf) y'
  have eq := gh_pair_unique Z idx xf yf (gh_code_pair_image V Z e pa) pair
  have hz : GhWideCode Z (e.map w) (e.map S) (e.map c) := by
    obtain ⟨κ,A,o,fs,T,R,L,B,p,h,_⟩ := rd
    exact ⟨κ,A,o,fs,T,R,L,B,p,h⟩
  have valid := (gh_wide_code_absolute Z V e hw hw' onto).mpr hz
  exact ⟨y,a,y',pa,(gh_wide_read_absolute Z V e hw hw' valid).mpr (eq.symm ▸ rd)⟩

#print axioms witness_pull
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
